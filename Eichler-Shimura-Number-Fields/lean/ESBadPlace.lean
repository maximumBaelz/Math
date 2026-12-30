import ESParameterBridge
import ESFormTame
import ESUntwist

/-!
# Both bad-place conclusions from the covariant constituent

The same basis change on the Tate constituent is used for the Euler
polynomial and the conductor. The second step specializes the calculation
to gln's chosen place and invokes its local-global and untwisting clauses.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace NumberFieldES.GoodReduction.GeometricPlace

open NumberField Module
open MainClauses.AbelianCuspForms (Rep Pair Constituent)
open MainClauses.ArithmeticGeometry.AbelianModularity
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF)
open WeilDeligneTheory (ptV)

variable {k : Fld} [NumberField k] {E : Type} [Field E] [NumberField E]
    {A : InertiaData.{0,0} k} {v : Place k} (B : GeometricPlace E A v)
    {ℓ : ℕ} [Fact ℓ.Prime] {t : Rep k ℓ 2}
    {P : Pair k ℂ} {π : CF k} {m a : ℕ}

theorem exponent_from_block (hv : v ∈ A.bad) (localTheory : B.BrauerInput)
    (hp : ¬ B.p - 1 ∣ 2 * finrank ℚ E)
    (hrk : π.rk = 2) (hlocal : LocalGlobalCompatibilityAt P π v) (ha : FormExponent π v a)
    (σ : PadicAlgCl ℓ ≃+* ℂ) (ht : Constituent P.A (fun e => σ.symm (P.φ e)) m t)
    (away : (ℓ : 𝓞 k) ∉ v.asIdeal) (hb : B.IsBlock t) : a = 2 := by
  have hP : (ptV k v).P.IsMaximal := (ptV k v).max
  obtain ⟨c, hm⟩ := B.aligned_block hb (ptV k v).P (ptV k v).ov
  obtain ⟨⟨V, hV⟩, ⟨U, hU⟩, e⟩ :=
    hlocal.weilDeligne ℓ (σ.symm.toRingHom.comp P.E.subtype) c 2 m t ht
  have iso := e σ.symm (fun _ => rfl) V U hV hU
  have att := (hV.resolve_right (fun h => away h.1)).2
  obtain ⟨hN, hblock⟩ := B.parameter_of_attached (x := ptV k v) hm σ att iso
  obtain ⟨W, hW, _, _, hw⟩ := Untwist.untwist U hU (by decide) hN
  exact B.form_tame_bad_two hv localTheory hp hrk W
    (B.parameter_of_same_inertia (x := ptV k v) hblock hw) hW ha

theorem bad_place_from_block (hv : v ∈ A.bad) (localTheory : B.BrauerInput)
    (hrk : π.rk = 2) (hlocal : LocalGlobalCompatibilityAt P π v) (ha : FormExponent π v a)
    (σ : PadicAlgCl ℓ ≃+* ℂ) (ht : Constituent P.A (fun e => σ.symm (P.φ e)) m t)
    (away : (ℓ : 𝓞 k) ∉ v.asIdeal) (hb : B.IsBlock t)
    {Q : Polynomial P.E} (hQ : Realizes P v Q) :
    Q = 1 ∧ (A.order v).totient ∣ 2 * finrank ℚ E ∧
      (¬ B.p - 1 ∣ 2 * finrank ℚ E → a = 2) ∧
      (2 * finrank ℚ E + 1 < B.p → a = 2) := by
  have he := fun hp => B.exponent_from_block hv localTheory hp hrk hlocal ha σ ht away hb
  refine ⟨B.bad_inverse_one hv (σ.symm.toRingHom.comp P.E.subtype) t ht away hb hQ,
    B.totient_bound localTheory, he, ?_⟩
  intro hlarge
  apply he
  intro hd
  have hh := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 2) (Module.finrank_pos (R := ℚ) (M := E))) hd
  omega

end NumberFieldES.GoodReduction.GeometricPlace

#print axioms NumberFieldES.GoodReduction.GeometricPlace.exponent_from_block
#print axioms NumberFieldES.GoodReduction.GeometricPlace.bad_place_from_block