module

public import Papers.HKOYEPositivity.SpectrumChecks

/-! # Elementary rows in degree 5, group 1 of 1

The table uses the canonical partition order, with signed bytes stored
by increasing t-degree. The power identities are checked once per
conjugate pair. All five specializations are checked in both rows.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum

/-- The elementary row of shape [1, 1, 1, 1, 1], ordered by partition content. -/
def data5_0 : List Code := [
    [],
    [],
    [],
    [],
    [],
    [],
    [129, 127, 127, 128, 128, 129, 129, 129, 127, 127, 127, 128, 128, 129, 129, 127]]

/-- The elementary row of shape [2, 1, 1, 1], ordered by partition content. -/
def data5_1 : List Code := [
    [],
    [],
    [],
    [],
    [],
    [32897, 32894, 32896, 32897, 32641, 33408, 32894, 32641, 32640, 32896, 33408, 32640],
    [33151, 32641, 32641, 32896, 33151, 32896, 32896, 33151, 32896, 32641, 32641, 33151]]

/-- The elementary row of shape [2, 2, 1], ordered by partition content. -/
def data5_2 : List Code := [
    [],
    [],
    [],
    [],
    [8421505, 8421502, 8421248, 8421762, 8422015, 8486528, 8290176, 8421760, 8552576, 8355968],
    [8421759, 8421249, 8421249, 8356224, 8487039, 8487039, 8421249, 8356224, 8356224, 8486784],
    [8486784, 8355969, 8356479, 8487039, 8421249, 8356224, 8487039, 8486529, 8355969, 8421759]]

/-- The elementary row of shape [3, 1, 1], ordered by partition content. -/
def data5_3 : List Code := [
    [],
    [],
    [],
    [2155905153, 2155904894, 2155905664, 2155839618, 2172812927, 2122350976, 2155774080, 2189525120, 2139127936],
    [2155905407, 2155904897, 2155904642, 2139193982, 2172617087, 2189328257, 2122481792, 2139193472, 2172616832],
    [2155970687, 2155774082, 2155905152, 2156036222, 2139062657, 2189459072, 2155905152, 2122351232, 2172682112],
    [2172616577, 2139193727, 2139193727, 2172616577, 2155905152, 2139193727, 2172616577, 2172616577, 2139193727]]

/-- The elementary row of shape [3, 2], ordered by partition content. -/
def data5_4 : List Code := [
    [],
    [],
    [551911719041, 551911718782, 551911653761, 551928693120, 551894744960, 547600040064, 560518430848, 547616751744],
    [551911719295, 551911718785, 551894941825, 551928496255, 556206686080, 547616752000, 547633528960, 556189909120],
    [551911784575, 551911587970, 551895007615, 551928496000, 551928496000, 556189843840, 543321915520, 556206620800],
    [551928495745, 551894876800, 547633660030, 556189843585, 547616817535, 560501522305, 551878230400, 547650305920],
    [556189843840, 547616882815, 551928430465, 551911719040, 551911719040, 547633594240, 556206555265, 551895007615]]

/-- The elementary row of shape [4, 1], ordered by partition content. -/
def data5_5 : List Code := [
    [],
    [36170086419038337, 36170086418972542, 36170086419169921, 36171190225567616, 35886403829137536, 36734140179054720, 35888611442327680],
    [36170086419104126, 36170086402195331, 36168982645997696, 36452665202278271, 36170086385549696, 35326765312278656, 36731932565864576],
    [36170086435815551, 36170082090516866, 36170095025749631, 36168982612509056, 36453760402096256, 35606036987609216, 36451561378971776],
    [36170090713939586, 36170082124137086, 35889710953955711, 36170086419038336, 36450461884120961, 36730833054302336, 35609339783774336],
    [36171185913823361, 36167887429468286, 36171185913823361, 36170086419038336, 35888615754071936, 36733027748971136, 35888615754071936],
    [36450457589219711, 35889715248856961, 36170086419038336, 36170086419038336, 36170086419038336, 35889715248856961, 36450457589219711]]

/-- The elementary row of shape [5], ordered by partition content. -/
def data5_6 : List Code := [
    [155349338263263407046164609, 155349338263263402734354303, 155349338335604683707613568, 155344597305356122327122048, 156563004968444048590274688, 154140412443648777871458432],
    [155349338263263411357974908, 155349338190639564519998083, 155354097523796270223752833, 154149857321012271136014208, 151713097624713013663662208, 160180300656155911375585408],
    [155349338263545977222692483, 155349319816520432865017983, 155344597521814786087551358, 157762485910412605700276608, 156558264010819342671380608, 151732024056467297730068608],
    [155349338335322096283844483, 155344597378262547965247358, 156558264082595461732532608, 155344615896781641207545983, 157771893749890189015220608, 151727320136728506072596608],
    [155349356709723811050783358, 155349338263263407046164608, 154145134810413118198415233, 154145134810413118198415233, 155349338263263407046164608, 157757726722503580737044608],
    [155354060557686483647103358, 154140430962450445602095233, 155349338263263407046164608, 155349338263263407046164608, 154140430962450445602095233, 157762430570466253333364608],
    [156553523269653291889295233, 155349338263263407046164608, 155349338263263407046164608, 155349338263263407046164608, 155349338263263407046164608, 154145153256873522203033983]]

/-- Power-product identities between shapes [1, 1, 1, 1, 1] and [5]. -/
theorem power5_0 :
    exchanges 5 [1, 1, 1, 1, 1] data5_0 data5_6 = true := by
  decide +kernel

/-- Normalization, elementary support and all finite comparisons for [1, 1, 1, 1, 1]. -/
theorem accepted5_0 :
    CheckedRow 5 [1, 1, 1, 1, 1] data5_0 data5_6 := by
  refine ⟨?_, Or.inl power5_0, ?_⟩
  · decide +kernel
  · decide +kernel

/-- Normalization, elementary support and all finite comparisons for [5]. -/
theorem accepted5_6 :
    CheckedRow 5 [5] data5_6 data5_0 := by
  refine ⟨?_, Or.inr power5_0, ?_⟩
  · decide +kernel
  · decide +kernel

/-- Power-product identities between shapes [2, 1, 1, 1] and [4, 1]. -/
theorem power5_1 :
    exchanges 5 [2, 1, 1, 1] data5_1 data5_5 = true := by
  decide +kernel

/-- Normalization, elementary support and all finite comparisons for [2, 1, 1, 1]. -/
theorem accepted5_1 :
    CheckedRow 5 [2, 1, 1, 1] data5_1 data5_5 := by
  refine ⟨?_, Or.inl power5_1, ?_⟩
  · decide +kernel
  · decide +kernel

/-- Normalization, elementary support and all finite comparisons for [4, 1]. -/
theorem accepted5_5 :
    CheckedRow 5 [4, 1] data5_5 data5_1 := by
  refine ⟨?_, Or.inr power5_1, ?_⟩
  · decide +kernel
  · decide +kernel

/-- Power-product identities between shapes [2, 2, 1] and [3, 2]. -/
theorem power5_2 :
    exchanges 5 [2, 2, 1] data5_2 data5_4 = true := by
  decide +kernel

/-- Normalization, elementary support and all finite comparisons for [2, 2, 1]. -/
theorem accepted5_2 :
    CheckedRow 5 [2, 2, 1] data5_2 data5_4 := by
  refine ⟨?_, Or.inl power5_2, ?_⟩
  · decide +kernel
  · decide +kernel

/-- Normalization, elementary support and all finite comparisons for [3, 2]. -/
theorem accepted5_4 :
    CheckedRow 5 [3, 2] data5_4 data5_2 := by
  refine ⟨?_, Or.inr power5_2, ?_⟩
  · decide +kernel
  · decide +kernel

/-- Power-product identities between shapes [3, 1, 1] and [3, 1, 1]. -/
theorem power5_3 :
    exchanges 5 [3, 1, 1] data5_3 data5_3 = true := by
  decide +kernel

/-- Normalization, elementary support and all finite comparisons for [3, 1, 1]. -/
theorem accepted5_3 :
    CheckedRow 5 [3, 1, 1] data5_3 data5_3 := by
  refine ⟨?_, Or.inl power5_3, ?_⟩
  · decide +kernel
  · decide +kernel


end LeanSF.HKOYEPositivity.Certificate.Spectrum
