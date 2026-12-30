import ESPowerDensity
import ESCheb01
import ESWangLift

/-!
# Pointwise fixed roots from local powers outside a finite set

The set of excluded places can depend on the element. The conclusion
permits a different root for each automorphism, as needed for descent.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace NumberFieldES.Wang
open NumberField
open scoped Pointwise
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (principalIdele₄)
open NumberFieldES.GoodReduction (Place)

theorem fixed_root {k : Fld} [NumberField k] {S : Finset (Place k)}
    (u : kˣ) {N : ℕ} (hn : 0 < N)
    (h : ∀ v ∉ S, ∃ b : (v.adicCompletion k)ˣ, b ^ N = eval v (principalIdele₄ k u))
    (g : Gal(AlgebraicClosure k/k)) :
    ∃ z : AlgebraicClosure k, z ^ N = algebraMap k (AlgebraicClosure k) u.val ∧ g z = z :=
  fixed_root_from_places ESDeter.finite_chebotarev u hn (lift_outside u hn) h g

end NumberFieldES.Wang
#print axioms NumberFieldES.Wang.fixed_root