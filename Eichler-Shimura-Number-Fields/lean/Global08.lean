import ArbitraryES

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

abbrev J (x : Pt) := LocalInertiaGroup x.k x.P


/-- The one-dimensional integrality statement in the same normalization
and at the same level as the upstream Artin conductor. -/
def RankOneIntegrality (x : Pt) : Prop :=
  ∀ (N : Fld), Lev x N → ∀ χ : J x →* ℂ,
    (∀ g : J x, g.val ∈ Gal N → χ g = 1) →
    ∃ b : ℕ, artin x N (subgroupExtendByZero₃ χ) = (b : ℂ)

private theorem inertial_norm (χ : J x →* ℂ) (hN : FiniteDimensional ℚ N)
    (hχ : ∀ g : J x, g.val ∈ Gal N → χ g = 1)
    (g : J x) : ‖χ g‖ = 1 := by
  have : IsGalois ℚ CharactersWithLocalConditions.Qb := IsGalois.mk
  have hidx : N.fixingSubgroup.index ≠ 0 := by
    rw [← N.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  obtain ⟨n, hn, _, he⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hidx g.val
  apply Complex.norm_eq_one_of_pow_eq_one _ hn.ne'
  rw [← map_pow]
  exact hχ _ (by rw [Subgroup.coe_pow]; exact he)



variable {H : Type} [Group H]

/-- A commutative two-dimensional representation over the complex numbers
has a common eigenline. No assertion of diagonalizability is needed. -/
theorem eigenline (ρ : H →* Matrix (Fin 2) (Fin 2) ℂ)
    (hc : ∀ a b, ρ a * ρ b = ρ b * ρ a) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g, ∃ c : ℂ, ρ g *ᵥ v = c • v := by
  by_cases h : ∀ a, ∃ c : ℂ, ∀ u, ρ a *ᵥ u = c • u
  · refine ⟨1, one_ne_zero, ?_⟩
    intro g
    obtain ⟨c, he⟩ := h g
    exact ⟨c, he _⟩
  push Not at h
  obtain ⟨a, ha⟩ := h
  obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue (ρ a).mulVecLin
  let S := Module.End.eigenspace (ρ a).mulVecLin c
  have htop : S ≠ ⊤ := by
    intro hs
    obtain ⟨u, hu⟩ := ha c
    apply hu
    exact Module.End.mem_eigenspace_iff.mp (show u ∈ S by rw [hs]; trivial)
  have hS : Module.finrank ℂ S = 1 := by
    have hp : 0 < Module.finrank ℂ S := Nat.pos_of_ne_zero (fun e => hc' (Submodule.finrank_eq_zero.mp e))
    have hl := Submodule.finrank_lt htop
    simp at hl
    omega
  obtain ⟨v, hv, hm⟩ := finrank_eq_one_iff'.mp hS
  refine ⟨v, fun he => hv (Subtype.ext he), ?_⟩
  intro g
  have he : ρ g *ᵥ v.val ∈ S := by
    have hv' := Module.End.mem_eigenspace_iff.mp v.property
    apply Module.End.mem_eigenspace_iff.mpr
    rw [mulVecLin_apply, mulVec_mulVec, hc, ← mulVec_mulVec]
    rw [mulVecLin_apply] at hv'
    rw [hv', mulVec_smul]
  obtain ⟨b, hb⟩ := hm ⟨_, he⟩
  exact ⟨b, congrArg Subtype.val hb.symm⟩

theorem eigencharacter (ρ : H →* Matrix (Fin 2) (Fin 2) ℂ)
    (hc : ∀ a b, ρ a * ρ b = ρ b * ρ a) :
    ∃ (χ : H →* ℂ) (v : Fin 2 → ℂ), v ≠ 0 ∧ ∀ g, ρ g *ᵥ v = χ g • v := by
  obtain ⟨v, hv, h⟩ := eigenline ρ hc
  choose f hf using h
  have ho : f 1 = 1 := by
    apply smul_left_injective ℂ hv
    dsimp only
    rw [← hf, map_one, one_mulVec, one_smul]
  have hm : ∀ g g', f (g * g') = f g * f g' := by
    intro g g'
    apply smul_left_injective ℂ hv
    dsimp only
    rw [← hf, map_mul, ← mulVec_mulVec, hf, mulVec_smul, hf, mul_comm, mul_smul]
  exact ⟨⟨⟨f, ho⟩, hm⟩, v, hv, hf⟩

private theorem trace_eigen {A : Matrix (Fin 2) (Fin 2) ℂ} {v : Fin 2 → ℂ}
    {c : ℂ} (hv : v ≠ 0) (he : A *ᵥ v = c • v)
    (hd : A.det = 1) (hn : ‖c‖ = 1) : A.trace = c + conj c := by
  have hz : c ≠ 0 := by
    rintro rfl
    simp at hn
  rw [← Complex.inv_eq_conj hn, Matrix.trace, Fin.sum_univ_two]
  change A 0 0 + A 1 1 = _
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  simp [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  rw [Matrix.det_fin_two] at hd
  apply (mul_right_cancel₀ hz)
  rw [add_mul c, inv_mul_cancel₀ hz]
  by_cases h : v 0 = 0
  · have h' : v 1 ≠ 0 := by
      intro he'
      apply hv
      funext i
      fin_cases i
      · exact h
      · exact he'
    apply mul_right_cancel₀ h'
    linear_combination (c - A 0 0) * h1 + A 1 0 * h0 + v 1 * hd
  · apply mul_right_cancel₀ h
    linear_combination (c - A 1 1) * h0 + A 0 1 * h1 + v 0 * hd
private theorem artin_add_conj (φ θ : G → ℂ)
    (he : ∀ g ∈ LocalInertiaGroup x.k x.P, φ g = θ g + conj (θ g)) :
    artin x N φ = artin x N θ + conj (artin x N θ) := by
  by_cases h : Finite (InertiaQuotientGroup x N)
  · let := Fintype.ofFinite (InertiaQuotientGroup x N)
    unfold artin
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_div₀, map_natCast,
      ← add_div, map_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [he 1 (Subgroup.one_mem _), he g.out g.out.property, map_mul,
      map_natCast, map_sub]
    ring
  · have : Infinite (InertiaQuotientGroup x N) := not_finite_iff_infinite.mp h
    simp [artin, Nat.card_eq_zero_of_infinite]

/-- Apply the one-dimensional integrality theorem to the actual character
of a common eigenline. The determinant hypothesis is needed only on inertia. -/
theorem even_exponent {a : ℕ} (V : WeilDeligneRep₂ x.k x.P ℂ 2)
    (ha : IsArtinExponent (x := x) V a) (hn : V.N = 0)
    (hc : ∀ u v : x.W, u.val ∈ J x → v.val ∈ J x → V.ρ u * V.ρ v = V.ρ v * V.ρ u)
    (hw : J x ≤ x.W)
    (hd : ∀ g : x.W, g.val ∈ LocalInertiaGroup x.k x.P → (V.ρ g).det = 1)
    (harf : RankOneIntegrality x) : Even a := by
  obtain ⟨⟨N, hN⟩, h⟩ := ha
  let e := Subgroup.inclusion hw
  obtain ⟨χ, v, hv, he⟩ := eigencharacter (V.ρ.comp e)
    (fun u w => hc (e u) (e w) u.property w.property)
  have hl : ∀ g : J x, g.val ∈ Gal N → χ g = 1 := by
    intro g hgn
    apply smul_left_injective ℂ hv
    dsimp only
    rw [← he, MonoidHom.comp_apply, hN.2 (e g) g.property hgn, one_mulVec, one_smul]
  obtain ⟨b, hb⟩ := harf N hN.1 χ hl
  have hh : ∀ g ∈ LocalInertiaGroup x.k x.P, ch V.ρ g =
      subgroupExtendByZero₃ χ g + conj (subgroupExtendByZero₃ χ g) := by
    intro g hg
    let i : J x := ⟨g, hg⟩
    have ht := trace_eigen hv (he i) (hd (e i) hg) (inertial_norm χ hN.1.1 hl i)
    unfold ch subgroupExtendByZero₃
    rw [dite_eq_left (hw hg), dite_eq_left hg]
    exact ht
  have hi : V.invN = V.inv := by
    simp [WeilDeligneRep₂.invN, hn]
  have had := h N hN
  rw [hi, add_sub_cancel_right, artin_add_conj _ _ hh, hb, map_natCast] at had
  exact ⟨b, by exact_mod_cast had⟩

private theorem conj_primes (L : Fld) [NumberField L] (P Q : Ideal Zb)
    [P.IsPrime] [Q.IsPrime] (h : P.under (𝓞 L) = Q.under (𝓞 L)) :
    ∃ g ∈ Gal L, Q = (g : G) • P := by
  have : CompactSpace (Gal L) := isCompact_iff_compactSpace.mp
    (L.fixingSubgroup_isClosed.isCompact)
  let : TopologicalSpace Zb := ⊥
  have : DiscreteTopology Zb := ⟨rfl⟩
  have : ContinuousSMul (Gal L) Zb := by
    apply continuousSMul_iff_stabilizer_isOpen.mpr
    intro x
    have he : (MulAction.stabilizer (Gal L) x : Set (Gal L)) =
        Subtype.val ⁻¹' (MulAction.stabilizer G (x : Qb) : Set G) := by
      ext g
      change g • x = x ↔ g.val (x : Qb) = x
      exact ⟨fun he => congrArg (fun z : Zb => (z : Qb)) he, fun h' => by
        apply RingOfIntegers.ext
        exact h'⟩
    rw [he]
    exact (stabilizer_isOpen_of_isIntegral (K := ℚ) (x : Qb)).preimage
      continuous_subtype_val
  have : SMulCommClass (Gal L) (𝓞 L) Zb := by
    constructor
    intro g z a
    apply RingOfIntegers.ext
    change g.val ((z.val : Qb) * a.val) = (z.val : Qb) * g.val a.val
    rw [map_mul, (L.mem_fixingSubgroup_iff _).mp g.property z.val z.val.property]
  have : Algebra.IsInvariant (𝓞 L) Zb (Gal L) := by
    constructor
    intro b hb
    have he : b.val ∈ L := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup L]
      exact (IntermediateField.mem_fixedField_iff _ _).mpr
        (fun g hg => congrArg (fun z : Zb => (z : Qb)) (hb ⟨g, hg⟩))
    let z : L := ⟨b.val, he⟩
    have hz : IsIntegral ℤ z := by
      exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ L Qb)
        (algebraMap L Qb).injective).mp b.property
    exact ⟨⟨z, hz⟩, rfl⟩
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := Gal L) P Q h
  exact ⟨g, g.property, hg⟩
private theorem product_sup {U : Type} [Group U] (I K : Subgroup U)
    (hn : ∀ r ∈ I, ∀ k ∈ K, r * k * r⁻¹ ∈ K) :
    ∀ g ∈ (I ⊔ K : Subgroup U), ∃ k ∈ K, ∃ i ∈ I, g = k * i := by
  rw [Subgroup.sup_eq_closure]
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with hg | hg
    · exact ⟨1, Subgroup.one_mem _, g, hg, (one_mul _).symm⟩
    · exact ⟨g, hg, 1, Subgroup.one_mem _, (mul_one _).symm⟩
  | one => exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, (one_mul _).symm⟩
  | mul a b _ _ ha hb =>
    obtain ⟨u, hu, r, hr, rfl⟩ := ha
    obtain ⟨v, hv, s, hs, rfl⟩ := hb
    exact ⟨u * (r * v * r⁻¹), Subgroup.mul_mem _ hu (hn _ hr _ hv),
      r * s, Subgroup.mul_mem _ hr hs, by group⟩
  | inv a _ ha =>
    obtain ⟨u, hu, r, hr, rfl⟩ := ha
    have ht := hn _ (Subgroup.inv_mem _ hr) _ (Subgroup.inv_mem _ hu)
    exact ⟨_, ht, r⁻¹, Subgroup.inv_mem _ hr, by group⟩



/-- The finite extension cut out by the inertia image in the level field. -/
private theorem inertia_field (hN : Lev x N) :
    ∃ (L : Fld), FiniteDimensional ℚ L ∧ x.k ≤ L ∧ L ≤ N ∧
      Gal L = J x ⊔ Gal N ∧ ∀ g ∈ Gal L, ∃ k ∈ Gal N, ∃ i ∈ J x, g = k * i := by
  let H := J x ⊔ Gal N
  have hfd := hN.1
  have hop : IsOpen (H : Set G) := H.isOpen_of_mem_nhds
    (Filter.mem_of_superset (N.fixingSubgroup_isOpen.mem_nhds (Subgroup.one_mem _))
      (show (Gal N : Set G) ⊆ H from (le_sup_right : Gal N ≤ H)))
  let L : Fld := IntermediateField.fixedField H
  have hle : L ≤ N :=
    (IntermediateField.fixedField_antitone (show N.fixingSubgroup ≤ H from le_sup_right)).trans
      (InfiniteGalois.fixedField_fixingSubgroup N).le
  have hge : x.k ≤ L := by
    have hH : H ≤ Gal x.k := sup_le inf_le_right
      (IntermediateField.fixingSubgroup_antitone hN.2.1)
    exact (InfiniteGalois.fixedField_fixingSubgroup x.k).ge.trans
      (IntermediateField.fixedField_antitone hH)
  have hL : Gal L = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hop⟩
  refine ⟨L, FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective, hge, hle, hL, ?_⟩
  rw [hL]
  exact product_sup _ _ (fun i hi => hN.2.2 i hi.2)

private def agrees (N : Fld) (a b : G) : Prop :=
  ∀ z ∈ N, a z = b z

private theorem agrees_iff {a b : G} :
    agrees N a b ↔ a⁻¹ * b ∈ Gal N := by
  rw [CharactersWithLocalConditions.Gal, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · exact fun h z hz => by
      rw [AlgEquiv.mul_apply, ← h z hz]
      exact a.symm_apply_apply z
  · exact fun h z hz => by
      have he := h z hz
      rw [AlgEquiv.mul_apply] at he
      exact (congrArg a he.symm).trans (a.apply_symm_apply (b z))

private theorem agrees_conjugate (hN : Lev x N) {b : G} (hb : b ∈ Gal N)
    {a : G} (ha : a ∈ J x) : agrees N a (MulAut.conj b a) := by
  apply agrees_iff.mpr
  have e := hN.2.2 _ (Subgroup.inv_mem _ ha.2) b hb
  rw [MulAut.conj_apply, ← mul_assoc, ← mul_assoc]
  rw [inv_inv] at e
  exact Subgroup.mul_mem _ e (Subgroup.inv_mem _ hb)

private theorem inertia_transport {y : Pt} (hle : x.k ≤ y.k) (hJ : J x ≤ Gal y.k)
    {b : G} (hb : b ∈ Gal y.k) (hP : y.P = b • x.P) (a : G) :
    a ∈ J x ↔ MulAut.conj b a ∈ J y := by
  have e : a ∈ x.P.inertia G ↔ MulAut.conj b a ∈ y.P.inertia G := by
    rw [hP, Ideal.inertia_smul, Subgroup.map_equiv_eq_comap_symm]
    simp [mul_assoc]
  constructor
  · intro h
    exact ⟨e.mp h.1, Subgroup.mul_mem _ (Subgroup.mul_mem _ hb (hJ h))
      (Subgroup.inv_mem _ hb)⟩
  · intro h
    have h' := Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hb) h.2) hb
    rw [MulAut.conj_apply, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
      mul_assoc, inv_mul_cancel, mul_one] at h'
    exact ⟨e.mpr h.1, IntermediateField.fixingSubgroup_antitone hle h'⟩

private theorem quotient_transport {y : Pt} (hN : Lev x N)
    (hle : x.k ≤ y.k) (hJ : J x ≤ Gal y.k) (hle' : y.k ≤ N)
    {b : G} (hb : b ∈ Gal N) (hP : y.P = b • x.P) :
    ∃ e : InertiaQuotientGroup x N ≃ InertiaQuotientGroup y N,
      ∀ g, agrees N g.out.val (e g).out.val := by
  let c : J x ≃ J y := Equiv.subtypeEquiv (MulAut.conj b).toEquiv
    (inertia_transport hle hJ (IntermediateField.fixingSubgroup_antitone hle' hb) hP)
  have eq (a : J x) : agrees N a.val (c a).val :=
    agrees_conjugate hN hb a.property
  have hr : ∀ a d : J x, QuotientGroup.leftRel ((Gal N).subgroupOf (J x)) a d ↔
      QuotientGroup.leftRel ((Gal N).subgroupOf (J y)) (c a) (c d) := by
    intro a d
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply,
      Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_mul,
      Subgroup.coe_inv, Subgroup.coe_inv, ← agrees_iff, ← agrees_iff]
    exact ⟨fun h z hz => ((eq a z hz).symm.trans (h z hz)).trans (eq d z hz),
      fun h z hz => ((eq a z hz).trans (h z hz)).trans (eq d z hz).symm⟩
  let e : InertiaQuotientGroup x N ≃ InertiaQuotientGroup y N :=
    Quotient.congr c hr
  refine ⟨e, fun g => ?_⟩
  have hu : (↑(c g.out) : InertiaQuotientGroup y N) = ↑(e g).out := by
    exact (congrArg e g.out_eq).trans (e g).out_eq.symm
  have hh : agrees N (c g.out).val (e g).out.val := agrees_iff.mpr (QuotientGroup.eq (s := (Gal N).subgroupOf (J y))
      (a := c g.out) (b := (e g).out) |>.mp hu)
  exact fun z hz => (eq g.out z hz).trans (hh z hz)

private theorem same_weights {y : Pt} {b : G} (hb : b ∈ Gal N)
    (hP : y.P = b • x.P) {u v : G} (h : agrees N u v) :
    iOf N x.P u = iOf N y.P v := by
  have he : y.P.under (𝓞 N) = x.P.under (𝓞 N) := by
    ext z
    change algebraMap (𝓞 N) Zb z ∈ y.P ↔ algebraMap (𝓞 N) Zb z ∈ x.P
    have ht : b⁻¹ • algebraMap (𝓞 N) Zb z = algebraMap (𝓞 N) Zb z := by
      apply RingOfIntegers.ext
      exact (N.mem_fixingSubgroup_iff _).mp (Subgroup.inv_mem _ hb)
        (z.val : Qb) z.val.property
    rw [hP, Ideal.mem_pointwise_smul_iff_inv_smul_mem, ht]
  have hram : InRam N x.P = InRam N y.P := by
    unfold InRam
    rw [he]
  have hr : (fun i => InRam N x.P i u) = fun i => InRam N y.P i v := by
    funext i
    rw [← hram]
    unfold InRam
    apply propext
    exact forall_congr' fun z => by rw [h (z.val : Qb) z.val.property]
  unfold iOf
  rw [hr]

private theorem artin_transport {y : Pt} (hN : Lev x N)
    (hle : x.k ≤ y.k) (hJ : J x ≤ Gal y.k) (hle' : y.k ≤ N)
    {b : G} (hb : b ∈ Gal N) (hP : y.P = b • x.P)
    (φ θ : G → ℂ)
    (ht : ∀ u ∈ J x, ∀ v ∈ J y, agrees N u v → φ u = θ v) :
    artin x N φ = artin y N θ := by
  obtain ⟨e, he⟩ := quotient_transport hN hle hJ hle' hb hP
  have h1 := ht 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _) (fun _ _ => rfl)
  unfold artin
  rw [Nat.card_congr e, ← finsum_comp_equiv e]
  congr 1
  refine finsum_congr fun a => ?_
  rw [h1, same_weights hb hP (he a), ht _ a.out.property _ (e a).out.property (he a)]

private theorem in_weil (x : Pt)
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

private theorem agrees_mul (hN : Lev x N) {a b c d : G}
    (hc : c ∈ J x) (h1 : agrees N a b) (h2 : agrees N c d) :
    agrees N (a * c) (b * d) := by
  have he := hN.2.2 _ (Subgroup.inv_mem _ hc.2) _ (agrees_iff.mp h1)
  rw [inv_inv] at he
  apply agrees_iff.mpr
  have hs := Subgroup.mul_mem _ he (agrees_iff.mp h2)
  rw [mul_assoc _ c, mul_inv_cancel_left] at hs
  rw [_root_.mul_inv_rev, ← mul_assoc, mul_assoc _ a⁻¹]
  exact hs

private theorem extend_char (hN : Lev x N) {L : Fld}
    (hde : ∀ g ∈ Gal L, ∃ k ∈ Gal N, ∃ i ∈ J x, g = k * i)
    (χ : J x →* ℂ)
    (hχ : ∀ g : J x, g.val ∈ Gal N → χ g = 1) :
    ∃ f : Gal L →* ℂ,
      (∀ g : Gal L, ‖f g‖ = 1) ∧ (∀ g : Gal L, g.val ∈ Gal N → f g = 1) ∧
      ∀ g : Gal L, ∀ a : J x, agrees N a.val g.val → f g = χ a := by
  have hpre (g : Gal L) : ∃ i : J x, agrees N i.val g.val := by
    obtain ⟨k, hk, i, hi, he⟩ := hde g g.property
    refine ⟨⟨i, hi⟩, agrees_iff.mpr ?_⟩
    change i⁻¹ * g.val ∈ Gal N
    have ht := hN.2.2 _ (Subgroup.inv_mem _ hi.2) _ hk
    rw [inv_inv] at ht
    rw [he, ← mul_assoc]
    exact ht
  choose pre hpre using hpre
  let f (g : Gal L) := χ (pre g)
  have hval (g : Gal L) (a : J x) (h : agrees N a.val g.val) : f g = χ a := by
    have he : agrees N a.val (pre g).val :=
      fun z hz => (h z hz).trans (hpre g z hz).symm
    have htriv := hχ (a⁻¹ * pre g) (agrees_iff.mp he)
    calc
      _ = χ (a * (a⁻¹ * pre g)) := by rw [mul_inv_cancel_left]
      _ = _ := by rw [map_mul χ a, htriv, mul_one]
  have hf (g : Gal L) (hg : g.val ∈ Gal N) : f g = 1 := by
    have h : agrees N (1 : J x).val g.val := agrees_iff.mpr (by simpa)
    rw [hval _ _ h, map_one]
  have hmul (g g' : Gal L) : f (g * g') = f g * f g' := by
    rw [hval _ (pre g * pre g') (agrees_mul hN (pre g').property (hpre _) (hpre _)),
      map_mul]
  refine ⟨⟨⟨f, hf _ (Subgroup.one_mem _)⟩, hmul⟩, ?_, hf, hval⟩
  exact fun g => inertial_norm χ hN.1 hχ (pre g)

open MainClauses.ArithmeticGeometry.Artin

private def one_rep {L : Fld} (f : Gal L →* ℂ) :
    Gal L →* LocalLanglandsTheory.Mat 1 :=
  (Matrix.scalar (Fin 1)).toMonoidHom.comp f

private theorem one_artin {L : Fld} (f : Gal L →* ℂ) (hu : ∀ g : Gal L, ‖f g‖ = 1)
    (hfd : FiniteDimensional ℚ N) (ht : ∀ g : Gal L, g.val ∈ Gal N → f g = 1) :
    LocalLanglandsTheory.IsArtin (one_rep f) := by
  constructor
  · intro g
    have hz : f g ≠ 0 := by
      intro h
      simpa [h] using hu g
    ext i j
    fin_cases i
    fin_cases j
    simp [one_rep, Matrix.mul_apply, ← Complex.inv_eq_conj (hu g), hz]
  · exact ⟨N, hfd, fun g hg => by simp [one_rep, ht _ hg]⟩

private theorem ch_restrict {y : Pt} (hw : J y ≤ y.W) {f : Gal y.k →* ℂ}
    (h : LocalLanglandsTheory.IsArtin (one_rep f)) {g : G} (hg : g ∈ J y) :
    ch (restriction h y.P).ρ g = f ⟨g, hg.2⟩ := by
  simp [ch, subgroupExtendByZero₃, hw hg, restriction, one_rep, Matrix.trace]
  rfl

/-- Only nonnegative integral exponents for finite global characters are needed. -/
def GlobalRankOne : Prop :=
  ∀ (L : Fld) [NumberField L] (r : Gal L →* LocalLanglandsTheory.Mat 1)
    (h : LocalLanglandsTheory.IsArtin r) (v : AutomorphicTensorProduct.Pl L),
    ∃ a, IsArtinExponent (x := WeilDeligneTheory.ptV L v) (atPlace h v) a

/-- Derive local rank-one integrality from global Artin integrality.
The inertia fixed field at the chosen level makes the inertia character a
global finite character. Conjugacy of primes and transport of quotient
representatives ensure the same lower-numbering sum is being evaluated. -/
theorem rank_one_integrality (hc : GlobalRankOne)
    (hf : ∀ x : Pt, ∃ F, CharactersWithLocalConditions.IsFrob x.k x.P F)
    (x : Pt) : RankOneIntegrality x := by
  intro N hN χ hχ
  obtain ⟨L, hfd, hle, hle', hL, hdec⟩ := inertia_field hN
  have : NumberField L := { to_finiteDimensional := hfd }
  have hJ : J x ≤ Gal L := le_sup_left.trans hL.ge
  obtain ⟨f, hu, ht, he⟩ := extend_char hN hdec χ hχ
  have hr := one_artin f hu hN.1 ht
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 L) := (WeilDeligneTheory.ptP L hfd x.P x.max).v
  let y := WeilDeligneTheory.ptV L v
  have hp : x.P.under (𝓞 L) = y.P.under (𝓞 L) := y.ov.symm
  have hx' := x.max
  have hy' := y.max
  obtain ⟨g, hg, hgP⟩ := conj_primes L x.P y.P hp
  obtain ⟨b, hb, i, hi, rfl⟩ := hdec g hg
  have hiP : i • x.P = x.P := Ideal.inertia_le_stabilizer x.P hi.1
  rw [mul_smul, hiP] at hgP
  obtain ⟨a, ha⟩ := hc L (one_rep f) hr v
  have hn : IsLevel (x := y) (atPlace hr v) N := by
    refine ⟨⟨hN.1, hle', fun g hg => hN.2.2 g
      (IntermediateField.fixingSubgroup_antitone hle hg)⟩, ?_⟩
    intro u hu'' hu'
    change Matrix.scalar (Fin 1) (f ⟨u.val, hu''.2⟩) = 1
    rw [ht _ hu', map_one]
  have heq := ha.2 N hn
  have hi' : (atPlace hr v).invN = (atPlace hr v).inv := by
    simp [atPlace, restriction, WeilDeligneRep₂.invN]
  rw [hi', add_sub_cancel_right] at heq
  refine ⟨a, ?_⟩
  rw [heq]
  apply artin_transport (y := y) hN hle hJ hle' hb hgP
  intro u hu' g hg' h
  exact ((show subgroupExtendByZero₃ χ u = χ ⟨u, hu'⟩ by
    unfold subgroupExtendByZero₃
    rw [dite_eq_left hu']).trans (he ⟨g, hg'.2⟩ ⟨u, hu'⟩ h).symm).trans
      (ch_restrict (y := y) (in_weil y (hf y)) hr hg').symm

theorem global_rank_one_from_gln : GlobalRankOne := by
  intro L hL r h v
  have ha := Results.artin_type_implies_artin.1.1.2.2.2.2.2.1
  obtain ⟨⟨_, _, a, _, _, _, _, hv, _⟩, _⟩ := ha L 1 r h
  exact ⟨a v, hv v⟩

theorem frobenius_from_gln (y : Pt) :
    ∃ F, CharactersWithLocalConditions.IsFrob y.k y.P F := by
  have hf := Results.words.2.2.2.2.2.2.2.1
  exact ⟨_, (hf.2 y).2.2.2.2.2.2.1⟩

theorem rank_one_from_gln (x : Pt) : RankOneIntegrality x :=
  rank_one_integrality global_rank_one_from_gln frobenius_from_gln x

open AbelianMotives.ClassicalResults₂.WeightOneSystems (FormExponent IsRec)
open MainClauses.AbelianCuspForms (Place)
open AutomorphicTensorProduct (CF)
open WeilDeligneTheory (ptV)

theorem form_even_inertia {k : Fld} [NumberField k] {π : CF k} {v : Place k} {a : ℕ}
    (hp : ParallelTwo π)
    (V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2) (hr : IsRec π v V)
    (ha : FormExponent π v a) (hn : V.N = 0)
    (hc : ∀ u w : (ptV k v).W, u.val ∈ LocalInertiaGroup (ptV k v).k (ptV k v).P →
      w.val ∈ LocalInertiaGroup (ptV k v).k (ptV k v).P → V.ρ u * V.ρ w = V.ρ w * V.ρ u)
    (hd : ∀ g : (ptV k v).W, g.val ∈ LocalInertiaGroup (ptV k v).k (ptV k v).P →
      (V.ρ g).det = 1) : Even a := by
  have hh := ha.2
  rw [hp.1] at hh
  exact even_exponent (x := ptV k v) V (hh V hr) hn hc
    (in_weil _ (frobenius_from_gln _)) hd (rank_one_from_gln _)

theorem form_even {k : Fld} [NumberField k] {π : CF k} {v : Place k} {a : ℕ}
    (hp : ParallelTwo π)
    (V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2) (hr : IsRec π v V)
    (ha : FormExponent π v a) (hn : V.N = 0)
    (hc : ∀ u w, V.ρ u * V.ρ w = V.ρ w * V.ρ u)
    (hd : ∀ g : (ptV k v).W, g.val ∈ LocalInertiaGroup (ptV k v).k (ptV k v).P →
      (V.ρ g).det = 1) : Even a := by
  exact form_even_inertia hp V hr ha hn (fun u w _ _ => hc u w) hd

end NumberFieldES.Conductor


