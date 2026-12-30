import ESWildRamification

/-!
# First-order character of inertia

For a nonzero maximal ideal I of a Dedekind domain, inertia acts by
scalars on I/I². Conjugation by an arithmetic Frobenius lift raises
these scalars to the cardinality of the base residue field.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField
open scoped Pointwise Classical

namespace NumberFieldES.Ramification

variable {R G J : Type*} [CommRing R]
  [Group G] [MulSemiringAction G R] [Group J]
  {I : Ideal R}

/-- The endomorphism action on the first graded piece. -/
def ScalarOn (I : Ideal R) (g : G) (a : R) : Prop :=
  ∀ y ∈ I, g • y - a * y ∈ I ^ 2

theorem stable_square (g : G) (h : ∀ y ∈ I, g • y ∈ I) :
    ∀ y ∈ I ^ 2, g • y ∈ I ^ 2 := by
  let σ := MulSemiringAction.toRingHom G R g
  have hm : I.map σ ≤ I := Ideal.map_le_iff_le_comap.mpr (fun {z} hz => h z hz)
  intro y hy
  have hy' := Ideal.mem_map_of_mem σ hy
  rw [Ideal.map_pow] at hy'
  exact (pow_le_pow_left' hm 2) hy'

theorem inertia_stable {g : G} (hg : g ∈ I.inertia G) (y : R) (hy : y ∈ I) :
    g • y ∈ I := by
  simpa using I.add_mem (Ideal.mem_inertia.mp hg y) hy

theorem scalar_exists [IsDedekindDomain R] (hI : I ≠ 0) {g : G} (hg : g ∈ I.inertia G) :
    ∃ a : R, ScalarOn I g a := by
  obtain ⟨u, hu⟩ := IsDedekindDomain.exists_sup_span_eq
    (show I^2 ≤ I by rw [pow_two]; exact Ideal.mul_le_left)
    (pow_ne_zero _ hI)
  have uI : u ∈ I := I.span_singleton_le_iff_mem.mp (le_sup_right.trans_eq hu)
  have dec (x : R) (hx : x ∈ I) : ∃ a : R, x - a * u ∈ I^2 := by
    rw [← hu, Submodule.mem_sup] at hx
    obtain ⟨b, hb, c, hc, rfl⟩ := hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hc
    exact ⟨a, by simpa using hb⟩
  obtain ⟨a, ha⟩ := dec _ (inertia_stable hg _ uI)
  refine ⟨a, ?_⟩
  intro y hy
  obtain ⟨b, hb⟩ := dec y hy
  have h1 := stable_square g (inertia_stable hg) _ hb
  rw [smul_sub, smul_mul'] at h1
  have h2 : (g • b - b) * (g • u) ∈ I ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul (Ideal.mem_inertia.mp hg b) (inertia_stable hg _ uI)
  convert (I ^ 2).sub_mem ((I ^ 2).add_mem ((I ^ 2).add_mem h1 h2)
    ((I ^ 2).mul_mem_left b ha)) ((I ^ 2).mul_mem_left a hb) using 1
  ring

theorem ScalarOn.unique [IsDedekindDomain R] {g : G} {a b : R} (ha : ScalarOn I g a) (hb : ScalarOn I g b)
    (hI : I ≠ 0) : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b := by
  apply Ideal.Quotient.eq.mpr
  apply Ideal.dvd_span_singleton.mp
  apply (mul_dvd_mul_iff_right hI).mp
  apply Ideal.dvd_iff_le.mpr
  apply Ideal.span_singleton_mul_le_iff.mpr
  intro z hz
  rw [← pow_two]
  convert (I ^ 2).sub_mem (hb z hz) (ha z hz) using 1
  ring

theorem ScalarOn.mul {g g' : G} {a b : R} (ha : ScalarOn I g a)
    (hb : ScalarOn I g' b) (hg' : g' ∈ I.inertia G) : ScalarOn I (g * g') (a * b) := by
  intro y hy
  rw [mul_smul]
  convert (I ^ 2).add_mem (ha _ (inertia_stable hg' _ hy))
    ((I ^ 2).mul_mem_left a (hb y hy)) using 1
  ring

theorem ScalarOn.congr {g : G} {a b : R} (ha : ScalarOn I g a)
    (hab : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b) : ScalarOn I g b := by
  intro y hy
  rw [pow_two]
  have he := ha y hy
  rw [pow_two] at he
  convert (I * I).add_mem he (Ideal.mul_mem_mul (Ideal.Quotient.eq.mp hab) hy) using 1
  ring

theorem ScalarOn.frob [I.IsMaximal] {g : G} {a : R} (ha : ScalarOn I g a)
    {F : G} {q : ℕ} (hq : 0 < q) (hF : ∀ x : R, F • x - x^q ∈ I) :
    ScalarOn I (F * g * F⁻¹) (a^q) := by
  have hstable (z : R) (hz : z ∈ I) : F • z ∈ I := by
    simpa using I.add_mem (hF z) (I.pow_mem_of_mem hz q hq)
  refine ScalarOn.congr (a := F • a) ?_ (Ideal.Quotient.eq.mpr (hF a))
  intro y hy
  have hi : F⁻¹ • y ∈ I := by
    apply (inferInstance : I.IsPrime).mem_of_pow_mem q
    simpa using I.sub_mem hy (show y - (F⁻¹ • y)^q ∈ I by simpa using hF (F⁻¹ • y))
  have he := stable_square F hstable _ (ha _ hi)
  rw [smul_sub, smul_mul', smul_inv_smul] at he
  rwa [mul_smul, mul_smul]

theorem ScalarOn.kernel_power {g : G} (hg : g ∈ I.inertia G) (h : ScalarOn I g 1)
    {p : ℕ} (hpI : (p : R) ∈ I) (z : R) : g ^ p • z - z ∈ I^2 := by
  have aux (n : ℕ) : g ^ n • z - z - (n : R) * (g • z - z) ∈ I ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have ht := h _ (Ideal.mem_inertia.mp ((I.inertia G).pow_mem hg n) z)
      rw [smul_sub, one_mul] at ht
      rw [pow_succ' g n, mul_smul, Nat.cast_succ]
      convert (I^2).add_mem ht ih using 1
      ring
  have hu : (p : R) * (g • z - z) ∈ I^2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hpI (Ideal.mem_inertia.mp hg z)
  simpa using (I^2).add_mem (aux p) hu

theorem ScalarOn.kernel_period [IsDedekindDomain R] [I.IsMaximal] [Finite G] {g : G} (hg : g ∈ I.inertia G)
    (h : ScalarOn I g 1) {p : ℕ} (hp : p.Prime) (hpI : (p : R) ∈ I) :
    ∃ e : ℕ, ∀ z : R, (g ^ (p ^ e)) • z = z := by
  let σ := MulSemiringAction.toRingHom G R (g ^ p)
  have hiter (n : ℕ) (z : R) : σ^[n] z = (g ^ p) ^ n • z := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]; rfl
  obtain ⟨e, he⟩ := power_of_prime I σ (Ideal.IsPrime.ne_top inferInstance)
    (h.kernel_power hg hpI) hp hpI (orderOf_pos (g ^ p))
    (fun z => by rw [hiter, pow_orderOf_eq_one, one_smul])
  exact ⟨e + 1, fun z => by rw [pow_succ', pow_mul, ← hiter]; exact he z⟩

/-- The character on I/I², its tame Frobenius law and the period of
every element of its kernel on the ring. -/
theorem tame_character [IsDedekindDomain R] [I.IsMaximal] [Finite G]
    (s : J →* G) (hs : ∀ u, s u ∈ I.inertia G) (hI : I ≠ 0)
    {p q : ℕ} (hp : p.Prime) (hpI : (p : R) ∈ I)
    (F : G) (hq : 0 < q) (hF : ∀ z : R, F • z - z ^ q ∈ I) :
    ∃ χ : J →* (R ⧸ I)ˣ,
      (∀ u ∈ χ.ker, ∃ e : ℕ, ∀ z : R, (s u) ^ (p ^ e) • z = z) ∧
      ∀ u v, s v = F * s u * F⁻¹ → χ v = χ u ^ q := by
  choose a ha using fun u => scalar_exists hI (hs u)
  let χ : J →* (R ⧸ I) :=
    { toFun := fun u => Ideal.Quotient.mk I (a u)
      map_one' := by
        rw [← map_one (Ideal.Quotient.mk I)]
        exact (ha 1).unique (by intro z _; simp) hI
      map_mul' := by
        intro u v
        rw [← map_mul]
        exact (ha _).unique (by rw [map_mul]; exact (ha u).mul (ha v) (hs v)) hI }
  refine ⟨χ.toHomUnits, ?_, ?_⟩
  · intro u hu
    have he : Ideal.Quotient.mk I (a u) = 1 :=
      congrArg Units.val (MonoidHom.mem_ker.mp hu)
    rw [← map_one (Ideal.Quotient.mk I)] at he
    exact ((ha u).congr he).kernel_period (hs u) hp hpI
  · intro u v hv
    apply Units.ext
    change Ideal.Quotient.mk I (a v) = (Ideal.Quotient.mk I (a u)) ^ q
    rw [← map_pow]
    exact (ha v).unique (by rw [hv]; exact (ha u).frob hq hF) hI

/-- Descend the tame character to an arbitrary quotient of inertia.
The image of its kernel is the wild subgroup in that quotient. -/
theorem descend_character {Γ H : Type*} [Group Γ] [Group H] [IsCyclic H]
    (ρ : J →* Γ) (hs : Function.Surjective ρ) (χ : J →* H)
    {p q : ℕ} (hw : ∀ u ∈ χ.ker, ∃ e : ℕ, (ρ u) ^ (p ^ e) = 1)
    (φ : MulAut Γ) (hf : ∀ u, ∃ v, ρ v = φ (ρ u) ∧ χ v = χ u ^ q) :
    ∃ (W : Subgroup Γ) (_ : W.Normal), IsPGroup p W ∧ IsCyclic (Γ ⧸ W) ∧
      ∀ u, QuotientGroup.mk' W (φ u) = (QuotientGroup.mk' W u) ^ q := by
  let W := χ.ker.map ρ
  have hn : W.Normal := (inferInstance : χ.ker.Normal).map ρ hs
  let π := QuotientGroup.mk' W
  let f := π.comp ρ
  have hl : χ.ker ≤ f.ker := by
    intro u hu
    exact (QuotientGroup.eq_one_iff (N := W) (ρ u)).mpr ⟨u, hu, rfl⟩
  refine ⟨W, hn, ?_, ?_, ?_⟩
  · rintro ⟨_, u, hu, rfl⟩
    obtain ⟨e, he⟩ := hw u hu
    exact ⟨e, Subtype.ext he⟩
  · have hcyc : IsCyclic (J ⧸ χ.ker) :=
      isCyclic_of_surjective (QuotientGroup.quotientKerEquivRange χ).symm
        (QuotientGroup.quotientKerEquivRange χ).symm.surjective
    exact isCyclic_of_surjective (QuotientGroup.lift _ f hl)
      (QuotientGroup.lift_surjective_of_surjective _ f
        ((QuotientGroup.mk'_surjective W).comp hs) hl)
  · intro x
    obtain ⟨u, rfl⟩ := hs x
    obtain ⟨v, hv, hv'⟩ := hf u
    rw [← hv, ← map_pow, ← map_pow]
    have he := hl (show v * (u ^ q)⁻¹ ∈ χ.ker by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hv', mul_inv_cancel])
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at he
    exact he

end NumberFieldES.Ramification
#print axioms NumberFieldES.Ramification.tame_character
#print axioms NumberFieldES.Ramification.descend_character