import ESTaylorCosets

/-!
# The residue of a completed integer ring at a ray prime

First we classify local right cosets using elementary matrices.
The map from global integers to the completed integer ring induces an
isomorphism modulo a generator of the prime. Density in the complete field
supplies a rational approximation. Its denominator is invertible modulo
the prime, so the same residue can be represented by a global integer.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped Classical
namespace NumberFieldES.Taylor

abbrev GLtwo (R : Type) [CommRing R] := GL (Fin 2) R

section
variable {R F : Type} [CommRing R] [Field F]
def Double (D M : Mat R) : Prop :=
  ∃ A B : GLtwo R, M = A.val * D * B.val

omit [Field F] in
theorem branch_double (w : R) (l : F → R) (i : Option F) :
    Double !![w,0;0,1] (branch w l i) := by
  cases i with
  | none =>
    let J : GLtwo R := GeneralLinearGroup.mk'' !![0,1;1,0] (by simp [det_fin_two])
    refine ⟨J,J,?_⟩
    ext a b
    fin_cases a <;> fin_cases b <;> simp [J, branch,mul_apply,Fin.sum_univ_two]
  | some t =>
    let U : GLtwo R := GeneralLinearGroup.mk'' !![1,l t;0,1] (by simp [det_fin_two])
    refine ⟨U,1,?_⟩
    ext a b
    fin_cases a <;> fin_cases b <;> simp [U,branch,mul_apply,Fin.sum_univ_two]

omit [Field F] in
theorem Double.determinant {w : R} {M : Mat R} (h : Double !![w,0;0,1] M) :
    ∃ u : Rˣ, M.det = w * u.val := by
  obtain ⟨A,B,rfl⟩ := h
  refine ⟨GeneralLinearGroup.det A * GeneralLinearGroup.det B,?_⟩
  rw [det_mul,det_mul]
  change A.val.det * _ * B.val.det = w * (A.val.det * B.val.det)
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one, mul_one, zero_mul, sub_zero]
  ring

theorem local_right_cosets [IsDomain R] (f : R →+* F) (w : R) (hw : w ≠ 0)
    (ker : ∀ x : R, f x = 0 ↔ w ∣ x) (l : F → R) (hl : ∀ t, f (l t) = t)
    (M : Mat R) (hM : ∃ u : Rˣ, M.det = w * u.val) :
    ∃! i, ∃ B : GLtwo R, M = branch w l i * B.val := by
  obtain ⟨u,hu⟩ := hM
  let U : GLtwo R := GeneralLinearGroup.mk'' !![u.val,0;0,1] (by
    simpa only [det_fin_two, of_apply, cons_val_zero, cons_val_one, mul_one, zero_mul, sub_zero]
      using u.isUnit)
  let D := M * (U⁻¹).val
  have hU : U.val.det = u.val := by simp [U,det_fin_two]
  have hd : D.det = w := by
    apply mul_right_cancel₀ u.ne_zero
    rw [← hu, ← hU, ← det_mul]
    simp [D, mul_assoc]
  have equiv (i : Option F) :
      (∃ B : GLtwo R, M = branch w l i * B.val) ↔ Line f D i := by
    rw [line_iff_factor f w hw ker l hl D hd i]
    constructor
    · rintro ⟨B,hB⟩
      have he : D = branch w l i * (B * U⁻¹).val := by simp [D,hB,mul_assoc]
      refine ⟨_,?_,he⟩
      apply mul_left_cancel₀ hw
      have hd' := hd
      rw [he,det_mul,det_branch] at hd'
      exact hd'.trans (mul_one _).symm
    · rintro ⟨A,hA,he⟩
      let B : GLtwo R := GeneralLinearGroup.mk'' A (by rw [hA]; exact isUnit_one)
      refine ⟨B * U,?_⟩
      have h := congrArg (fun m => m * U.val) he
      simpa [B,D,mul_assoc] using h
  simp_rw [equiv]
  exact unique_line f w hw ker D hd

theorem full_double_cosets [IsDomain R] (f : R →+* F) (w : R) (hw : w ≠ 0)
    (ker : ∀ x : R, f x = 0 ↔ w ∣ x) (l : F → R) (hl : ∀ t, f (l t) = t)
    (M : Mat R) :
    Double !![w,0;0,1] M ↔ ∃! i, ∃ B : GLtwo R, M = branch w l i * B.val := by
  constructor
  · intro h
    exact local_right_cosets f w hw ker l hl M h.determinant
  · rintro ⟨i,⟨B,rfl⟩,_⟩
    obtain ⟨A,C,h⟩ := branch_double w l i
    exact ⟨A,C*B,by rw [h,mul_assoc,Units.val_mul]⟩

end
end NumberFieldES.Taylor

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology
open CharactersWithLocalConditions (Fld)
open MainClauses.AbelianCuspForms (Place)
open scoped Classical
namespace NumberFieldES.Taylor

variable {k : Fld} [NumberField k] {N : Ideal (𝓞 k)} {p : Good N} {w : 𝓞 k}

abbrev Vk (v : Place k) := v.adicCompletion k
abbrev Ov (v : Place k) := ↥(v.adicCompletionIntegers k)
abbrev iv (v : Place k) : 𝓞 k →+* Ov v := algebraMap _ _
abbrev jv (v : Place k) : Ov v →+* Vk v := algebraMap _ _
abbrev kv (v : Place k) : k →+* Vk v := algebraMap _ _

theorem jv_iv (v : Place k) (r : 𝓞 k) : jv v (iv v r) = kv v r.val := rfl

theorem iv_unit_iff (v : Place k) (a : 𝓞 k) : IsUnit (iv v a) ↔ a ∉ v.asIdeal := by
  rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  change Valued.v (kv v a.val) = 1 ↔ _
  rw [show Valued.v (kv v a.val) = v.valuation k a.val from v.valuedAdicCompletion_eq_valuation' a.val]
  exact v.valuation_eq_one_iff_notMem (K := k)

theorem RayGenerator.iv_nonzero (hw : RayGenerator p w) (v : Place k) : iv v w ≠ 0 := by
  intro he
  have h := congrArg (jv v) he
  rw [jv_iv,map_zero] at h
  exact hw.nonzero ((kv v).injective (h.trans (map_zero _).symm))

theorem RayGenerator.iv_unit (hw : RayGenerator p w) (v : Place k) (hv : v ≠ p.val) :
    IsUnit (iv v w) := by
  rw [iv_unit_iff]
  intro h
  have hle : p.val.asIdeal ≤ v.asIdeal := by
    rw [hw.generates]
    exact (Ideal.span_singleton_le_iff_mem _).mpr h
  exact hv (HeightOneSpectrum.ext (p.val.isMaximal.eq_of_le v.isPrime.ne_top hle).symm)

theorem RayGenerator.local_reduction (hw : RayGenerator p w) :
    ∃ φ : Ov p.val →+* Residue p, (∀ a, φ (iv p.val a) = Ideal.Quotient.mk p.val.asIdeal a) ∧
      ∀ x, φ x = 0 ↔ iv p.val w ∣ x := by
  let v := p.val
  let f := Ideal.Quotient.mk v.asIdeal
  let I := Ideal.span {iv v w}
  let q := Ideal.Quotient.mk I
  have hnot : ¬ IsUnit (iv v w) := by
    rw [iv_unit_iff,not_not]
    change w ∈ p.val.asIdeal
    rw [hw.generates]
    exact Ideal.mem_span_singleton_self w
  have hI : I ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp hnot
  have : Nontrivial (Ov v ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  let F : Residue p →+* (Ov v ⧸ I) := Ideal.Quotient.lift v.asIdeal (q.comp (iv v)) (by
    intro a ha
    change q (iv v a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    rw [hw.generates, Ideal.mem_span_singleton] at ha
    exact map_dvd _ ha)
  let _ := Ideal.Quotient.field v.asIdeal
  have hF (a : 𝓞 k) : F (f a) = q (iv v a) := rfl
  have hsur : Function.Surjective F := by
    intro z
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective z
    let U := {y : Vk v | (jv v b - y) / jv v (iv v w) ∈ v.adicCompletionIntegers k}
    have hopen : IsOpen U :=
      (show IsOpen (v.adicCompletionIntegers k : Set (Vk v)) from
        Valued.isOpen_valuationSubring _).preimage (show Continuous (fun y : Vk v =>
        (jv v b - y) / jv v (iv v w)) by fun_prop)
    have hb : jv v b ∈ U := by simp [U]
    obtain ⟨x,hx⟩ := (v.denseRange_algebraMap k).exists_mem_open hopen ⟨_,hb⟩
    let c : Ov v := ⟨_,hx⟩
    have hne : jv v (iv v w) ≠ 0 := by
      rw [jv_iv]
      exact (map_ne_zero _).mpr hw.nonzero
    have he : kv v x = jv v (b - iv v w * c) := by
      rw [map_sub,map_mul]
      change kv v x = _ - _ * ((jv v b - kv v x) / jv v (iv v w))
      rw [mul_div_cancel₀ _ hne,sub_sub_cancel]
    have hx1 : v.valuation k x ≤ 1 := by
      rw [← v.valuedAdicCompletion_eq_valuation' x]
      change Valued.v (kv v x) ≤ 1
      rw [he]
      exact (b - iv v w * c).property
    obtain ⟨a,d,hd⟩ := v.exists_primeCompl_mul_eq_of_integer x hx1
    have hu : (b - iv v w * c) * iv v d.val = iv v a := by
      apply Subtype.ext
      change jv v ((b - iv v w * c) * iv v d.val) = jv v (iv v a)
      rw [map_mul,← he,jv_iv,jv_iv,← map_mul]
      exact congrArg (kv v) hd
    have hu' := congrArg q hu
    have hzero : q (iv v w) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _)
    rw [map_mul,map_sub,map_mul,hzero,zero_mul,sub_zero] at hu'
    have hd0 : f d.val ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp d.property
    refine ⟨f a / f d.val, ?_⟩
    rw [div_eq_mul_inv, map_mul, hF, ← hu',mul_assoc,← hF,← map_mul,mul_inv_cancel₀ hd0,
      map_one,mul_one]
  let E := RingEquiv.ofBijective F ⟨F.injective,hsur⟩
  refine ⟨E.symm.toRingHom.comp q, fun a => E.symm_apply_apply (f a), ?_⟩
  intro x
  change E.symm (q x) = 0 ↔ _
  rw [map_eq_zero_iff _ E.symm.injective,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]


def LocalBranches (p : Good N) (w : 𝓞 k) (M : Option (Residue p) → Mat (𝓞 k)) : Prop :=
  ∀ A : Mat (Ov p.val), Double !![iv p.val w,0;0,1] A ↔
    ∃! i, ∃ B : GLtwo (Ov p.val), A = (M i).map (iv p.val) * B.val

theorem RayGenerator.local_branches (hw : RayGenerator p w)
    (l : Residue p → 𝓞 k) (hl : ∀ t, Ideal.Quotient.mk p.val.asIdeal (l t) = t) :
    LocalBranches p w (branch w l) := by
  let _ := Ideal.Quotient.field p.val.asIdeal
  obtain ⟨f,hf,ker⟩ := hw.local_reduction
  have he (i : Option (Residue p)) : (branch w l i).map (iv p.val) =
      branch (iv p.val w) (fun t => iv p.val (l t)) i := by
    ext a b
    cases i <;> fin_cases a <;> fin_cases b <;> simp [branch]
  intro A
  simp_rw [he]
  exact full_double_cosets f _ (hw.iv_nonzero p.val) ker _ (fun t => (hf _).trans (hl t)) A

end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.RayGenerator.local_branches
#print axioms NumberFieldES.Taylor.RayGenerator.local_reduction
#print axioms NumberFieldES.Taylor.full_double_cosets