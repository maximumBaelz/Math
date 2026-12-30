import ESAnyDet
import ESChartB

/-!
A restriction on supercuspidal places requiring neither semistable
reduction nor a common special fibre. This controls the Weil action only.
A nonzero monodromy operator is not excluded.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open NumberField
open MainClauses.AbelianCuspForms (Place Pair)
open MainClauses.ArithmeticGeometry.AbelianModularity (Belongs motivic)
open CharactersWithLocalConditions (Fld G IsFrob)
open AutomorphicTensorProduct (CF)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (Rec Irr lf EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData)
open WeilDeligneTheory (ptV WeilDeligneRep₂)
open AbelianMotives.ClassicalResults₂.WeightOneSystems (IsRec)
open scoped Classical
namespace NumberFieldES.Upstream
open Conductor
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : Place k}
    {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {ψ : Fam k 2} {p : ℕ}

theorem Linked.exclude_tame_SC (h : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (hP : Belongs P π) (hp : ParallelTwo π) (hω : Trivial π)
    (hp' : p.Prime) (hv : (p : 𝓞 k) ∈ v.asIdeal)
    (hnd : ¬ p - 1 ∣ 2 * Module.finrank ℚ P.E)
    (hex : NoInversion (Ideal.absNorm v.asIdeal) (Module.finrank ℚ P.E)) :
    CommWeil (ψ.fin v) ∧ ∀ σ : Irr (lf v) 2, (r _ 2 σ).Iso (ψ.fin v) → ¬ σ.SC := by
  obtain ⟨U, hr, hh⟩ := numerical_weil hp hω hP hp' hv hnd hex
  have hc := h.comm_of_motivic ll hP U hr hh
  exact ⟨hc, fun σ hi => not_sc ll σ hi hc⟩

theorem Linked.tame_SC_order (h : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (hP : Belongs P π) (hp : ParallelTwo π) (hω : Trivial π)
    (hp' : p.Prime) (hv : (p : 𝓞 k) ∈ v.asIdeal)
    (hnd : ¬ p - 1 ∣ 2 * Module.finrank ℚ P.E)
    (σ : Irr (lf v) 2) (hi : (r _ 2 σ).Iso (ψ.fin v)) (hc : σ.SC) :
    ∃ U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2, IsRec (motivic π) v U ∧
      let Γ := (matInertia (x := ptV k v) U).range
      IsCyclic Γ ∧ 2 < Nat.card Γ ∧ Nat.card Γ ∣ Ideal.absNorm v.asIdeal + 1 ∧
      (Nat.card Γ).totient ∣ 2 * Module.finrank ℚ P.E ∧
      ∀ (F : G) (hF : IsFrob (ptV k v).k (ptV k v).P F),
        (U.ρ (⟨F, Subgroup.subset_closure hF⟩ : (ptV k v).W)).trace = 0 := by
  obtain ⟨U,hr,hd⟩ := any_parameter (v := v) hp hω hP
  have hn : ¬ ∀ a b, U.ρ a * U.ρ b = U.ρ b * U.ρ a :=
    fun hh => not_sc ll σ hi (h.comm_of_motivic ll hP U hr hh) hc
  obtain ⟨F,hF⟩ := frobenius_from_gln (ptV k v)
  obtain ⟨cyc, hcase⟩ := tame_alternative hP hp.1 U hr hd hp' hv hnd F hF
  obtain ⟨-, h2, hq, ht⟩ := hcase.resolve_left hn
  exact ⟨U,hr,cyc,h2,hq,ht,fun J hJ =>
    ((tame_alternative hP hp.1 U hr hd hp' hv hnd J hJ).2.resolve_left hn).1⟩

theorem numerical_family (π : CF k) (hp : ParallelTwo π) (hω : Trivial π) :
    ∃ (P : Pair k ℂ) (d : ℕ) (I : Ideal (𝓞 k)), ExactResult π P d I ∧
      ∃ a ε r, IsLocalLanglandsData a ε r ∧ ∃ ψ : Fam k 2, Linked ε r P π ψ ∧
      ∀ (v : Place k) (p : ℕ), p.Prime → (p : 𝓞 k) ∈ v.asIdeal →
        ¬ p - 1 ∣ 2 * Module.finrank ℚ P.E →
        NoInversion (Ideal.absNorm v.asIdeal) (Module.finrank ℚ P.E) →
        CommWeil (ψ.fin v) ∧ ∀ σ : Irr (lf v) 2, (r _ 2 σ).Iso (ψ.fin v) → ¬ σ.SC := by
  obtain ⟨P,d,I,R,-⟩ := number_field π hp
  have hb := R.arithmetic.matched.1
  obtain ⟨a,ε,r,ll,ψ,h⟩ := linked_from_gln hp hb
  exact ⟨P,d,I,R,a,ε,r,ll,ψ,h,fun _ _ => h.exclude_tame_SC ll hb hp hω⟩

end NumberFieldES.Upstream
#print axioms NumberFieldES.Upstream.numerical_family
#print axioms NumberFieldES.Upstream.Linked.tame_SC_order
