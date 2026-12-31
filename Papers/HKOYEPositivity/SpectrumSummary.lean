module

public import Papers.HKOYEPositivity.SpectrumTable0
public import Papers.HKOYEPositivity.SpectrumTable1
public import Papers.HKOYEPositivity.SpectrumTable2
public import Papers.HKOYEPositivity.SpectrumTable3
public import Papers.HKOYEPositivity.SpectrumTable4
public import Papers.HKOYEPositivity.SpectrumTable5
public import Papers.HKOYEPositivity.SpectrumTable6
public import Papers.HKOYEPositivity.SpectrumTable7
public import Papers.HKOYEPositivity.SpectrumTable8
public import Papers.HKOYEPositivity.SpectrumTable9
public import Papers.HKOYEPositivity.SpectrumTable10
public import Papers.HKOYEPositivity.SpectrumTable11

/-! # Unimodality through degree eleven and exponent five
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open Certificate.Spectrum


/-- Section 6. The entire coefficient sequence has a weak peak, for every
pair of partitions of the same size up to eleven and every k from one to
five. Degree zero is included. -/
theorem positiveElementary_unimodal {n k : ℕ} (hn : n ≤ 11) (μ ν : Nat.Partition n)
    (hk : 1 ≤ k) (hk' : k ≤ 5) : Unimodal (positiveElementary μ ν hk) := by
  interval_cases n
  · exact complete0.unimodal (by decide) μ ν hk hk'
  · exact complete1.unimodal (by decide) μ ν hk hk'
  · exact complete2.unimodal (by decide) μ ν hk hk'
  · exact complete3.unimodal (by decide) μ ν hk hk'
  · exact complete4.unimodal (by decide) μ ν hk hk'
  · exact complete5.unimodal (by decide) μ ν hk hk'
  · exact complete6.unimodal (by decide) μ ν hk hk'
  · exact complete7.unimodal (by decide) μ ν hk hk'
  · exact complete8.unimodal (by decide) μ ν hk hk'
  · exact complete9.unimodal (by decide) μ ν hk hk'
  · exact complete10.unimodal (by decide) μ ν hk hk'
  · exact complete11.unimodal (by decide) μ ν hk hk'

end LeanSF.HKOYEPositivity
