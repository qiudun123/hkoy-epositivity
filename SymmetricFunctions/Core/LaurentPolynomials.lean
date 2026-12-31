module

public import SymmetricFunctions.LaurentIntegrality
public import SymmetricFunctions.FiniteGeometricSymmetric

/-! # Laurent polynomials and finite q-integers

The constant coefficient of 1-q is a unit over the integers.
Use `LeanSF.LaurentIntegrality.of_difference_pow` to propagate integrality
to a Laurent quotient, then `exists_nat` for nonnegative coefficients.
Finite q-integers are the sums defined in `LeanSF.FiniteGeometric`.
-/
