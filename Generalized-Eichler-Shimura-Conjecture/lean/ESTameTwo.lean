import Global08

/-!
# Tame conductor at a bad place

Average the trace over the actual inertia quotient in the Artin sum.
The local input `WildWeight` concerns only the ramification filtration.
A prime-to-residue-characteristic exponent kills the wild image.
No diagonalization, monodromy assumption or semisimplicity is required.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
open NumberField Matrix
open CharactersWithLocalConditions (Fld G Gal)
open WeilDeligneTheory (Pt WW LocalInertiaGroup WeilDeligneRep₂ ch subgroupExtendByZero₃)
open MainClauses.ArithmeticGeometry (IsLevel IsArtinExponent)
open TotallyRealModularity.EllipticConductor
open scoped Classical ComplexConjugate Pointwise Topology

namespace NumberFieldES.Conductor

open CharactersWithLocalConditions (Qb Zb Ine)
variable {x : Pt} {N : Fld}

local instance : IsGalois ℚ Qb := IsGalois.mk

/-- Averaging over cosets when the subgroup acts trivially. -/
theorem trace_sum_of_no_fixed {H : Type} [Group H] (K : Subgroup H)
    [Fintype (H ⧸ K)] (ρ : H →* Matrix (Fin 2) (Fin 2) ℂ)
    (ht : ∀ g ∈ K, ρ g = 1)
    (hf : ∀ z, (∀ g, ρ g *ᵥ z = z) → z = 0) :
    (∑ g : H ⧸ K, (ρ g.out).trace) = 0 := by
  let S := ∑ g : H ⧸ K, ρ g.out
  have hs (x : H) : ρ x * S = S := by
    unfold S
    rw [Finset.mul_sum]
    refine Eq.trans ?_ (Equiv.sum_comp (MulAction.toPerm x) (fun q : H ⧸ K => ρ q.out))
    refine Finset.sum_congr rfl fun q _ => ?_
    change ρ x * ρ q.out = ρ (x • q).out
    have he : (↑(x * q.out) : H ⧸ K) = ↑(x • q).out :=
      (congrArg (fun t : H ⧸ K => x • t) q.out_eq).trans (x • q).out_eq.symm
    have hh := ht _ (QuotientGroup.eq.mp he)
    rw [← map_mul]
    exact calc
      ρ (x * q.out) = ρ (x * q.out) * ρ ((x * q.out)⁻¹ * (x • q).out) := by rw [hh, mul_one]
      _ = ρ (x • q).out := by rw [← map_mul, mul_inv_cancel_left]
  have hz : S = 0 := by
    apply Matrix.mulVec_injective
    funext z
    rw [Matrix.zero_mulVec]
    exact hf _ fun g => by rw [mulVec_mulVec, hs]
  rw [← Matrix.trace_sum, show (∑ g : H ⧸ K, ρ g.out) = 0 from hz, Matrix.trace_zero]

private theorem no_fixed_inertia (V : WeilDeligneRep₂ x.k x.P ℂ 2)
    (hfix : V.inv = ⊥) (hW : J x ≤ x.W) (z : Fin 2 → ℂ)
    (hz : ∀ g : J x, V.ρ (Subgroup.inclusion hW g) *ᵥ z = z) : z = 0 := by
  have hz' : z ∈ V.inv := by
    unfold WeilDeligneRep₂.inv
    simp only [Submodule.mem_iInf]
    intro w hw
    have he : V.ρ w *ᵥ z = z := hz ⟨w.val, hw⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec, he, one_mulVec, sub_self]
  rwa [hfix, Submodule.mem_bot] at hz'

private theorem qfinite (hN : Lev x N) : Finite (InertiaQuotientGroup x N) := by
  have : FiniteDimensional ℚ N := hN.1
  have hi : (Gal N).FiniteIndex := ⟨by
    rw [CharactersWithLocalConditions.Gal, ← N.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'⟩
  unfold InertiaQuotientGroup
  infer_instance

/-- Ramification-filtration input, independent of the representation. -/
def WildWeight (x : Pt) (p : ℕ) : Prop :=
  ∀ {N : Fld}, Lev x N → ∀ g ∈ J x, (¬ ∃ n : ℕ, g ^ p ^ n ∈ Gal N) →
    iOf N x.P g = 1

theorem tame_at_level {p m : ℕ} (V : WeilDeligneRep₂ x.k x.P ℂ 2)
    (hfix : V.inv = ⊥) (hW : J x ≤ x.W) (hN : IsLevel (x := x) V N)
    (hm : Nat.Coprime p m) (ht : ∀ g : x.W, g.val ∈ J x → V.ρ g ^ m = 1)
    (weight : WildWeight x p) :
    artin x N (ch V.ρ) = 2 := by
  let ρ := V.ρ.comp (Subgroup.inclusion hW)
  have hk : ∀ g ∈ (Gal N).subgroupOf (J x), ρ g = 1 :=
    fun g hg => hN.2 _ g.property hg
  let _ : Finite (InertiaQuotientGroup x N) := qfinite hN.1
  let _ := Fintype.ofFinite (InertiaQuotientGroup x N)
  have hzero := trace_sum_of_no_fixed ((Gal N).subgroupOf (J x)) ρ hk (no_fixed_inertia V hfix hW)
  have hch (g : J x) : ch V.ρ g.val = (ρ g).trace := by
    unfold ch subgroupExtendByZero₃
    rw [dite_eq_left (hW g.property)]
    rfl
  have hc : ch V.ρ 1 = 2 := by
    simpa using hch 1
  have hw (g : J x) :
      (iOf N x.P g.val : ℂ) * (ch V.ρ 1 - ch V.ρ g.val) = 2 - (ρ g).trace := by
    rw [hch, hc]
    by_cases hg : ∃ n : ℕ, g.val ^ p ^ n ∈ Gal N
    · obtain ⟨n,hn⟩ := hg
      have hp : ρ g ^ p ^ n = 1 := by
        rw [← map_pow]
        exact hk _ hn
      have h1 : ρ g = 1 := orderOf_eq_one_iff.mp
        (Nat.eq_one_of_dvd_coprimes (hm.pow_left n) (orderOf_dvd_of_pow_eq_one hp)
          (orderOf_dvd_of_pow_eq_one (ht _ g.property)))
      simp [h1]
    · rw [weight hN.1 _ g.property hg, Nat.cast_one, one_mul]
  unfold artin
  rw [finsum_eq_sum_of_fintype]
  simp_rw [hw]
  rw [Finset.sum_sub_distrib, hzero, sub_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card]
  have hx : (Fintype.card (InertiaQuotientGroup x N) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (div_eq_iff hx).mpr (mul_comm _ _)

theorem tame_two_of_inclusion {a p m : ℕ} (V : WeilDeligneRep₂ x.k x.P ℂ 2)
    (ha : IsArtinExponent (x := x) V a) (hfix : V.inv = ⊥) (hW : J x ≤ x.W)
    (hp : p.Prime) (hm : ¬ p ∣ m) (ht : ∀ g : x.W, g.val ∈ J x → V.ρ g ^ m = 1)
    (weight : WildWeight x p) : a = 2 := by
  obtain ⟨⟨N, hN⟩, h⟩ := ha
  have e := h N hN
  have hi : V.invN = V.inv := by
    simp [WeilDeligneRep₂.invN, hfix]
  rw [hi, add_sub_cancel_right, tame_at_level V hfix hW hN (hp.coprime_iff_not_dvd.mpr hm)
    ht weight] at e
  exact_mod_cast e

private theorem tame_in_weil (x : Pt)
    (hf : ∃ F, CharactersWithLocalConditions.IsFrob x.k x.P F) : J x ≤ x.W := by
  obtain ⟨F, hf⟩ := hf
  intro g hg
  have h : CharactersWithLocalConditions.IsFrob x.k x.P (g * F) := by
    refine ⟨Subgroup.mul_mem _ hg.2 hf.1, ?_⟩
    intro z
    rw [mul_smul]
    have he := Ideal.add_mem x.P ((Ideal.mem_inertia.mp hg.1) (F • z)) (hf.2 z)
    rwa [sub_add_sub_cancel] at he
  rw [← mul_inv_cancel_right g F]
  exact Subgroup.mul_mem x.W (Subgroup.subset_closure h)
      (Subgroup.inv_mem _ (Subgroup.subset_closure hf))

theorem tame_two {a p m : ℕ} (V : WeilDeligneRep₂ x.k x.P ℂ 2)
    (ha : IsArtinExponent (x := x) V a) (hfix : V.inv = ⊥) (hp : p.Prime)
    (hm : ¬ p ∣ m) (ht : ∀ g : x.W, g.val ∈ J x → V.ρ g ^ m = 1)
    (weight : WildWeight x p) : a = 2 :=
  tame_two_of_inclusion V ha hfix (tame_in_weil x (frobenius_from_gln x)) hp hm ht weight

open AbelianMotives.ClassicalResults₂.WeightOneSystems (FormExponent IsRec)
open MainClauses.AbelianCuspForms (Place)
open AutomorphicTensorProduct (CF)
open WeilDeligneTheory (ptV)

/-- Local conductor of the given unitary form. -/
theorem form_two {k : Fld} [NumberField k] {π : CF k} {v : Place k} {a p m : ℕ}
    (hrk : π.rk = 2) (V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2)
    (hr : IsRec π v V) (ha : FormExponent π v a) (hfix : V.inv = ⊥)
    (hp : p.Prime) (hm : ¬ p ∣ m)
    (ht : ∀ g : (ptV k v).W, g.val ∈ J (ptV k v) → V.ρ g ^ m = 1)
    (weight : WildWeight (ptV k v) p) : a = 2 := by
  have hh := ha.2
  rw [hrk] at hh
  exact tame_two V (hh V hr) hfix hp hm ht weight

end NumberFieldES.Conductor
