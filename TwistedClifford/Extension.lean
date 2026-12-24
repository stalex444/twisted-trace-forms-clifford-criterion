module

public import TwistedClifford.Basis
public import TwistedClifford.UnitaryAlgebra
public import TwistedClifford.Conjugacy
public import TwistedClifford.TorusLorentz
public import TwistedClifford.FormsMeet
public import TwistedClifford.CliffordMap

/-!
# The unitary Lie algebra, the classification and the torus: statements 12 to 31

* `Basis.lean`: the sixteen products are a basis, their traces, Pauli's conjugacy theorem.
* `UnitaryAlgebra.lean`: the unitary Lie algebra of the form in the Clifford basis; the action of
  the six products of two on the span of the members.
* `Conjugacy.lean`: the ten are closed under the commutator; Clifford sets of one form up to
  unitary conjugacy.
* `TorusLorentz.lean`: the multiplication torus against the six products of two and the fourfold
  product; the aligned Clifford sets.
* `FormsMeet.lean`: the operators skew, or self-adjoint, for two twisted forms.
* `CliffordMap.lean`: the Clifford map of the trace form.
-/
