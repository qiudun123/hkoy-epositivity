"""Build the proof index and test all links against the verified inventory."""
import argparse
import json
from pathlib import Path
import re

ROOT=Path(__file__).resolve().parents[1]
SECTIONS=['Introduction','Preliminaries','Recurrences for the inverse transition coefficients',
          'Paths and the proof of Theorem 1.4','Specialization and the proof of Theorem 1.2',
          'Concluding remarks']

def generate(write=False):
    def read(file):
        return json.loads((ROOT/'Verification'/file).read_bytes())
    m=read('Manuscript.json')
    names={x['name']:x for x in read('Declarations.json')['declarations']}
    targets={x['id']:x for x in read('Targets.json')['targets']}
    env,eqs,claims,context=(m[k] for k in ['environments','equations','claims','context'])
    assert m['revision']=='hkoy-epositivity-revised-v5' and m['pages']==23
    assert m['sha256']==dict(tex='80b96da124fb546b4ef52223b939469381bb04a913b5efe58781c2e1dae59b4d')
    assert (len(env),len(eqs),len(m['proofs']),len(m['items']),len(m['illustrations']))==(29,33,14,18,3)
    assert [e['number'] for e in env]==[f'{i}.{j}' for i,n in enumerate([4,6,7,5,7],1) for j in range(1,n+1)]
    assert [e['number'] for e in eqs]==[str(i) for i in range(1,34)]
    assert (len(m['headings']),len(m['unnumbered_displays']),len(m['embedded_graphics']),len(m['bibliography']))==(16,86,9,18)
    assert len({r['label'] for r in env+eqs+m['illustrations']+m['headings'] if 'label' in r})==73
    assert {r['number'] for r in env if r['state']=='OPEN_STATEMENT'}==set()
    assert [r['lines'][0] for r in claims if r['state']=='OPEN_STATEMENT']==[83,1120,1177,1185]
    assert {e['number'] for e in env if e['kind']=='conjecture'}=={'1.1'}
    assert env[0]['state']=='FORMALIZED' and 'hkoy-main' in env[0]['guards']
    assert set(targets)=={g for e in env for g in e['guards']}|set(sum(m['other_guards'].values(),[]))
    assert set(m['other_guards']['Earlier draft supplement'])=={g for g in targets if targets[g]['reference'].startswith('Earlier draft')}
    assert 'hkoy-unimodal' in m['other_guards']['Section 6']
    assert len({r['id'] for r in claims})==len(claims)
    direct={x for c in claims for x in c['declarations']}
    assert direct<=names.keys(),direct-names.keys()
    assert (len(claims),len(context),len(direct),sum(len(c['declarations']) for c in claims))==(408, 24, 955, 1477)
    for c in claims:
        assert c['declarations'] and len(set(c['declarations']))==len(c['declarations'])
        assert c['state'] in ('FORMALIZED','DEFINITION','OPEN_STATEMENT')
        assert c['statement'].strip() and c['id'].startswith(c['section']+'-')
    def refs(row):
        a,b=row['lines']
        return [c['id'] for c in claims if a<=c['lines'][1] and c['lines'][0]<=b]
    for x in env+eqs+m['illustrations']+m['proofs']+m['items']+m['unnumbered_displays']+m['embedded_graphics']:
        assert refs(x)==x['claims'] and x['claims'],x
        if 'page' in x:assert 1<=x['page']<=23
        if 'proof_of' in x:assert x['proof_of'] in {r['label'] for r in env}
    for x in env+eqs+m['illustrations']+m['proofs']+m['items']+m['unnumbered_displays']+m['embedded_graphics']+m['headings']+m['bibliography']:
        assert 1<=x['page']<=x.get('end_page',x['page'])<=23
        assert 1<=x['lines'][0]<=x['lines'][1]<=1231
        assert re.fullmatch('[0-9a-f]{64}',x['body_sha256'])
    def output(n,lines):
        dest=ROOT/'docs'/n
        data=('\n'.join(lines).rstrip()+'\n').encode()
        if write:
            dest.parent.mkdir(exist_ok=True,parents=True)
            dest.write_bytes(data)
        else:
            assert dest.read_bytes()==data,n
    def line(r):
        a,b=r['lines']
        return str(a) if a==b else f'{a}–{b}'
    def link(n,d=1):
        a=names[n]
        return '[`'+n.removeprefix('LeanSF.HKOYEPositivity.')+'`]('+'../'*d+a['source']+'#L'+str(a['line'])+')'
    def group(x):
        return ', '.join('['+i+'](map/'+i[:2]+'.md#item-'+i+')' for i in x['claims'])
    sections=['# Manuscript index','',
        'This index follows the six sections of **A proof of the Haglund–Kim–Oh–Yoo e-positivity conjecture**, revision v5.',
        'Theorem 1.2 proves Conjecture 1.1. Section 6 proves reciprocity and records unimodality up to degree eleven and exponent five.',
        'General unimodality, the requested chromatic expansion and the unrestricted positive-power Schur conjecture remain open.',
        '',f'The map has {len(claims)} mathematical entries and {len(context)} context notes. It links to {len(direct)} distinct declarations.',
        'The page numbers refer to a 23-page typesetting. Line numbers refer to the source with the SHA-256 digest below.',
        '', '`'+m['sha256']['tex']+'`','',
        '## By section','']
    for i,title in enumerate(SECTIONS,1):
        code=f'{i:02}'
        rows=[c for c in claims if c['section']==code]
        assert [c['id'] for c in rows]==[code+f'-{j:03}' for j in range(1,len(rows)+1)]
        sections.append(f'- [{i}. {title}](map/{code}.md) ({len(rows)} entries)')
        lines=[f'# {i}. {title}','','[Manuscript index](../MANUSCRIPT.md) · [Proof guide](../PROOF.md)','',
               'Short names use the namespace `LeanSF.HKOYEPositivity`. Links open the corresponding source lines.']
        for c in rows:
            state={'OPEN_STATEMENT':'Open in general',
                   'DEFINITION':'Definition','FORMALIZED':'Formalized'}[c['state']]
            lines+=['','## Item '+c['id'],'',f"**{state}** · Lines {line(c)} · {c['kind']}",'',
                    c['statement'],'',', '.join(link(n,2) for n in c['declarations'])]
        output('map/'+code+'.md',lines)
    sections+=['','## Numbered statements','',
               'The last column links to related theorems with explicit type checks.',
               '', '| Statement | Page | Lines | Entries | Related type guards |',
               '|---|---:|---:|---|---|']
    for e in env:
        gs=', '.join(link(targets[g]['theorem']) for g in e['guards']) or 'See entries'
        sections.append(f"| {e['kind'].capitalize()} {e['number']} | {e['page']} | {line(e)} | {group(e)} | {gs} |")
    sections+=['','## Other checked statements','']
    for group_name,gs in m['other_guards'].items():
        sections+=['### '+group_name,'']
        for g in gs:
            sections.append('- '+link(targets[g]['theorem'])+' — '+targets[g]['reference'])
        sections.append('')
    for key,title in [('equations','Numbered equations'),('illustrations','Figures'),('proofs','Proofs'),('items','List items'),
                      ('unnumbered_displays','Unnumbered displays'),('embedded_graphics','Embedded diagrams and tables')]:
        sections+=['','## '+title,'','| Reference | Page | Lines | Entries |','|---|---:|---:|---|']
        for i,e in enumerate(m[key],1):
            ref=e.get('proof_of',e.get('parent',e.get('kind','')))
            if key in ('equations','illustrations'):
                ref=e['number']+' · `'+e['label']+'`'
            elif key=='items':ref+=' '+e['marker']
            else: ref=str(i)+' · '+ref
            page=str(e['page'])+('–'+str(e['end_page']) if e.get('end_page',e['page'])!=e['page'] else '')
            sections.append(f'| {ref} | {page} | {line(e)} | {group(e)} |')
    sections+=['','## Context and historical reports','']
    for x in context:sections.append('- Lines '+line(x)+'. '+x['note'])
    sections+=['','[Machine-readable map](../Verification/Manuscript.json) · [Inventory](../Verification/Declarations.json) · [Rebuild instructions](VERIFICATION.md)']
    output('MANUSCRIPT.md',sections)
    print('Verified',len(claims),'entries and',len(direct),'direct references')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions must be enabled')
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    generate(p.parse_args().write)
