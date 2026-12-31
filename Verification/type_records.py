"""Read every multiline Lean type in declaration order and fail closed on unexpected output."""
import re

def parse_types(raw, names):
    text = raw.decode('utf-8')
    assert not any(m in text for m in ['...', '[truncated]', 'Term omitted', '⋯', '…'])
    assert not re.search(r'\b(?:warning|error):', text, re.I)
    heads = []
    # A closed type beginning with a let can be printed as "have x := ...;"
    # followed by unindented lines. Keep the exact bytes in the enclosing
    # block. Accept only the observed continuation syntax after a semicolon.
    continuation = re.compile(
        r'(?:have [^\s:]+ :=(?: [^\n]+;)?|Eq\.\{[^\n}]+\}(?: [^\n]*)?|'
        r'Membership\.mem\.\{0, 0\}(?: D \(Prod\.mk\.\{0, 0\} 0 0\) ∧)?|'
        r'HKOY\.Challenge\.Sorted μ μ 2 ∧|∃ (?:\([^\n]+\)|[\w₀-₉]+),)')
    for head in re.finditer(r'^@?([^\s:@]+?)(?=\.\{|\s|:)', text, re.M):
        start = head.start()
        if heads and text[start-2:start] == ';\n':
            end = text.find('\n', start)
            line = text[start:end if end >= 0 else len(text)]
            if continuation.fullmatch(line):
                assert re.search(r'(?: : |^ *)have [^ \n]+ :=[ \n]', text[heads[-1].start():start], re.M)
                if line.endswith((':=', '∧', 'Membership.mem.{0, 0}')):
                    assert end >= 0 and text[end+1:end+3]=='  '
                continue
        heads.append(head)
    assert len(heads) == len(names), (len(heads), len(names))
    assert text[:heads[0].start()].strip() == ''
    blocks = {}
    for i, (head, name) in enumerate(zip(heads, names, strict=True)):
        assert head[1] == name, (i, head[1], name)
        end = heads[i+1].start() if i+1 < len(heads) else len(text)
        block = text[head.start():end].rstrip()
        assert re.search(r'\s:\s', block), (i, name, block[:90])
        blocks[name] = block
    assert len(blocks) == len(names)
    return blocks

def test_parse_types():
    first = 'LeanSF.A : have x :=\n  F;\nhave y := G;\nEq.{1} x y'
    second = '@LeanSF.B.{u} : have z := R;\n∃ (h : P z),\n  Q h'
    raw = (first + '\n' + second + '\n').encode()
    names = ['LeanSF.A', 'LeanSF.B']
    assert parse_types(raw, names) == dict(zip(names, [first, second]))
    assert parse_types(raw.replace('∃ (h : P z),'.encode(), '∃ es,'.encode()), names)[names[1]].endswith('∃ es,\n  Q h')
    # The named arguments of a membership test and a conjunction may start at
    # the left margin after a local binding. Preserve their entire type.
    for tail in ['have terms :=\n  H;\n∃ a,\n  Q a',
                 'Membership.mem.{0, 0}\n  D x',
                 'Membership.mem.{0, 0} D (Prod.mk.{0, 0} 0 0) ∧\n  Q',
                 'HKOY.Challenge.Sorted μ μ 2 ∧\n  Q']:
        block='LeanSF.A : have D := F;\n'+tail
        assert parse_types((block+'\n').encode(), names[:1])=={names[0]:block}
    for bad in [raw + raw, b'LeanSF.A : have D := F;\nhave terms :=\n'+second.encode(),
                ('LeanSF.A : have D := F;\nHKOY.Challenge.Sorted : P\n'+second).encode(),
                ('LeanSF.A : have D := F;\nMembership.mem.{0, 0}\n'+second).encode(), raw.replace('∃ (h : P z),'.encode(), '∃ malformed binder,'.encode()), raw.replace(b'@LeanSF.B', b'@LeanSF.C'),
                raw.replace(b'Eq.{1}', b'Unknown.{1}'), first.encode(),
                raw.replace(b'Eq.{1}', b'Eq.{1} ...'), raw + b'warning: bad\n']:
        try:
            parse_types(bad, names)
        except AssertionError:
            continue
        raise AssertionError('Malformed type output was accepted')


if __name__ == '__main__':
    test_parse_types()
    print('Type-reader regression tests passed')
