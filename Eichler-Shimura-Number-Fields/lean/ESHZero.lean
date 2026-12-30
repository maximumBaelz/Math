import Challenge

/-!
# Degree zero and the cohomological dimension bound

The top trace gives a one-dimensional space in degree 2d. For x in H⁰,
multiplication by x on this line is a scalar c. Duality then gives x = c·1.
All pullbacks fix the cup unit, so endomorphisms have trace one on H⁰.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace NumberFieldES.Cohomology
open CategoryTheory AlgebraicGeometry
open ReciprocityAllWeights.EtaleCohomologyOfVarieties
open MainClauses.ArithmeticGeometry.Chow
open CharactersWithLocalConditions (Qb)

variable {X Y : Scheme.{0}} {d ℓ i : ℕ} [Fact ℓ.Prime] {f : X ⟶ Spec (.of Qb)}

theorem smooth_projective (hv : IsVariety d f) : UnitarySimilitudeShimura.SP d f := by
  obtain ⟨hs,n,e,hi,he⟩ := hv
  exact ⟨hs,n,e,inferInstance,he⟩

theorem variety_pure (hv : IsVariety d f) : IsPure d f := by
  obtain ⟨hs,n,e,hi,he⟩ := hv
  refine ⟨⟨n,e,hi,he⟩,⊤,dense_univ,?_⟩
  simpa only [Nat.zero_add] using
    (inferInstance : SmoothOfRelativeDimension (0+d) ((⊤ : X.Opens).ι ≫ f))

theorem weil (ℓ : ℕ) [Fact ℓ.Prime] : UnitarySimilitudeShimura.WeilCoh (EtaleCohomologyTheory.W ℓ) :=
  Results.hasse_weil_smooth_proper.2.2.1.1.1.1.2.1 ℓ

theorem finite_all (hv : IsVariety d f) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) :
    Module.Finite ℚ_[ℓ] (H ℓ X i) :=
  ((weil ℓ).fin f d (smooth_projective hv)).1 i

theorem high_zero (hv : IsVariety d f) (ℓ : ℕ) [Fact ℓ.Prime] {i : ℕ} (hi : 2*d < i) :
    Subsingleton (H ℓ X i) :=
  ((weil ℓ).fin f d (smooth_projective hv)).2 i hi

theorem one_cup (x : H ℓ X i) : adicCupProduct i (Nat.zero_add i) (one ℓ X) x = x :=
  (Results.hasse_weil_smooth_proper.2.2.1.1.2.2.1 ℓ).1 X i _ x

theorem cup_one (x : H ℓ X i) : adicCupProduct i (Nat.add_zero i) x (one ℓ X) = x := by
  have h := (Results.hasse_weil_smooth_proper.2.2.1.1.2.1.1 ℓ X).2.1
  rw [h i 0 i (Nat.add_zero i) (Nat.zero_add i), one_cup, mul_zero, pow_zero, one_smul]

theorem pull_one (ℓ : ℕ) [Fact ℓ.Prime] (a : X ⟶ Y) :
    pull a 0 (one ℓ Y) = one ℓ X :=
  ((Results.hasse_weil_smooth_proper.2.2.1.1.2.1.1 ℓ X).2.2 Y a).1

theorem top_rank [IsIntegral X] (hv : IsVariety d f) (ℓ : ℕ) [Fact ℓ.Prime] :
    Module.finrank ℚ_[ℓ] (H ℓ X (2*d)) = 1 := by
  have ht : TraceMap := Results.hasse_weil_smooth_proper.2.2.1.1.1.1.2.2.1
  have h := ht Qb ℓ (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero) d
  have hb := ((h.2 X f (variety_pure hv)).2.2 (inferInstance : IsIntegral X)).2
  exact (LinearEquiv.ofBijective (primeTrace ℓ d f) hb).finrank_eq.trans h.1

theorem cup_unit_ne_zero [IsIntegral X] (hv : IsVariety d f) (ℓ : ℕ) [Fact ℓ.Prime] :
    one ℓ X ≠ 0 := by
  obtain ⟨y,hy,_⟩ := finrank_eq_one_iff'.mp (top_rank hv ℓ)
  intro he
  have h := one_cup y
  rw [he,map_zero,LinearMap.zero_apply] at h
  exact hy h.symm

theorem zero_spanned [IsIntegral X] (hv : IsVariety d f) (x : H ℓ X 0) :
    ∃ c : ℚ_[ℓ], x = c • one ℓ X := by
  obtain ⟨y,_,hy⟩ := finrank_eq_one_iff'.mp (top_rank hv ℓ)
  have hd : Duality := Results.hasse_weil_smooth_proper.2.2.1.1.1.1.2.2.2.1
  obtain ⟨c,hc⟩ := hy (adicCupProduct (2*d) (Nat.zero_add _) x y)
  refine ⟨c, sub_eq_zero.mp ?_⟩
  apply (hd.1 ℓ d X f hv).1 0 (2*d) (Nat.zero_add _)
  intro z
  obtain ⟨r,rfl⟩ := hy z
  have hz : adicCupProduct (2*d) (Nat.zero_add _) (x - c • one ℓ X) y = 0 := by
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,one_cup,hc,sub_self]
  rw [map_smul,hz,smul_zero,map_zero]

theorem zero_rank [IsIntegral X] (hv : IsVariety d f) (ℓ : ℕ) [Fact ℓ.Prime] :
    Module.finrank ℚ_[ℓ] (H ℓ X 0) = 1 := by
  refine finrank_eq_one_iff'.mpr ⟨one ℓ X,cup_unit_ne_zero hv ℓ,?_⟩
  intro x
  obtain ⟨c,hc⟩ := zero_spanned hv x
  exact ⟨c,hc.symm⟩

theorem pull_zero [IsIntegral X] (hv : IsVariety d f) (ℓ : ℕ) [Fact ℓ.Prime] (a : X ⟶ X) :
    pull (ℓ := ℓ) a 0 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨c,rfl⟩ := zero_spanned hv x
  rw [map_smul,pull_one,LinearMap.id_apply]

theorem pull_zero_trace [IsIntegral X] (hv : IsVariety d f) (ℓ : ℕ) [Fact ℓ.Prime] (a : X ⟶ X) :
    LinearMap.trace ℚ_[ℓ] _ (pull (ℓ := ℓ) a 0) = 1 := by
  have := finite_all hv ℓ 0
  rw [pull_zero hv,LinearMap.trace_id,zero_rank hv,Nat.cast_one]

end NumberFieldES.Cohomology

#print axioms NumberFieldES.Cohomology.smooth_projective
#print axioms NumberFieldES.Cohomology.variety_pure
#print axioms NumberFieldES.Cohomology.finite_all
#print axioms NumberFieldES.Cohomology.high_zero
#print axioms NumberFieldES.Cohomology.one_cup
#print axioms NumberFieldES.Cohomology.cup_one
#print axioms NumberFieldES.Cohomology.pull_one
#print axioms NumberFieldES.Cohomology.top_rank
#print axioms NumberFieldES.Cohomology.cup_unit_ne_zero
#print axioms NumberFieldES.Cohomology.zero_spanned
#print axioms NumberFieldES.Cohomology.zero_rank
#print axioms NumberFieldES.Cohomology.pull_zero
#print axioms NumberFieldES.Cohomology.pull_zero_trace