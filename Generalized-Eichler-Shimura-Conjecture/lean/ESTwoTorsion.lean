import LiePowerC
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open scoped Classical
namespace NumberFieldES.Lie
variable {K : Type} [Field K] {P : Pair K ℂ} {A : AbelianVariety K}

namespace Two
def half (u : ZMod 2) : ℚ_[2] := (u.val : ℚ_[2]) / 2

theorem halves (a b : ℤ_[2]) :
    ‖(a : ℚ_[2]) / 2 - (b : ℚ_[2]) / 2‖ ≤ 1 ↔
    PadicInt.toZMod a = PadicInt.toZMod b := by
  rw [← sub_div, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  constructor
  · intro h
    refine ⟨⟨_,h⟩, ?_⟩
    apply Subtype.ext
    change (a : ℚ_[2]) - b = (↑(2 : ℕ) : ℚ_[2]) * (((a : ℚ_[2]) - b) / 2)
    field_simp
    ring
  · rintro ⟨c, hc⟩
    rw [← PadicInt.coe_sub, hc, PadicInt.coe_mul, PadicInt.coe_natCast]
    push_cast
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
    exact c.property

@[simp] theorem half_eq (u v : ZMod 2) : ‖half u - half v‖ ≤ 1 ↔ u = v := by
  simpa only [half, PadicInt.coe_natCast, map_natCast, ZMod.natCast_zmod_val] using halves (u.val : ℤ_[2]) (v.val : ℤ_[2])

theorem half_double (u : ZMod 2) : ‖half u + half u‖ ≤ 1 := by
  rw [← two_mul, half, mul_div_cancel₀ _ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
  exact (u.val : ℤ_[2]).property

theorem exists_half (x : ℚ_[2]) (h : ‖x + x‖ ≤ 1) :
    ∃ u : ZMod 2, ‖half u - x‖ ≤ 1 := by
  let a : ℤ_[2] := ⟨x+x,h⟩
  let u : ZMod 2 := PadicInt.toZMod a
  have ha : (a : ℚ_[2]) / 2 = x := by change (x+x)/2=x; ring
  have hx := (halves (u.val : ℤ_[2]) a).mpr (by rw [map_natCast, ZMod.natCast_zmod_val])
  rw [ha] at hx
  exact ⟨u,hx⟩
end Two
/-- Geometric two-torsion points. -/
def twoPoints (A : AbelianVariety K) :=
    {x : specOver K (AlgebraicClosure K) ⟶ A.X // x ^ 2 = 1}

theorem twoPoints_card {n : ℕ}
    {ρ : Representation ℚ_[2] (GaloisGroup K) (Fin n → ℚ_[2])}
    (S : TateModule A ρ) :
    Nat.card (twoPoints A) = 2 ^ n := by
  obtain ⟨m,b,hker⟩ := S.kernel
  have hnm : n = m := by
    simpa [Module.finrank_fintype_fun_eq_card] using Module.finrank_eq_card_basis b
  let e := b.equivFun
  have ker (x) : S.point x = 1 ↔ ∀ i, ‖e x i‖ ≤ 1 := hker x
  have eq (x y) : S.point x = S.point y ↔ ∀ i, ‖e x i - e y i‖ ≤ 1 := by
    have hs : S.point (x-y) * S.point y = S.point x := by
      rw [← S.point_add, sub_add_cancel]
    calc
      _ ↔ S.point (x-y) = 1 := by
        rw [← hs]
        exact ⟨fun h => mul_right_cancel (h.trans (_root_.one_mul _).symm), fun h => by rw [h, _root_.one_mul]⟩
      _ ↔ _ := by rw [ker, map_sub]; rfl
  have sq (x) : S.point x ^ 2 = 1 ↔ ∀ i, ‖e x i + e x i‖ ≤ 1 := by
    rw [pow_two, ← S.point_add, ker, map_add]
    rfl
  let v : (Fin m → ZMod 2) → (Fin n → ℚ_[2]) := fun c => e.symm (fun i => Two.half (c i))
  have hv (c i) : e (v c) i = Two.half (c i) := by simp [v]
  let f : (Fin m → ZMod 2) → twoPoints A := fun c =>
    ⟨S.point (v c), (sq _).mpr fun i => by rw [hv]; exact Two.half_double _⟩
  have hin : Function.Injective f := by
    intro c d h
    have hcd : S.point (v c) = S.point (v d) := congrArg Subtype.val h
    funext i
    simpa only [hv, Two.half_eq] using (eq _ _).mp hcd i
  have hsur : Function.Surjective f := by
    rintro ⟨z,hz⟩
    obtain ⟨x,hx⟩ := (S.range z).mpr ⟨1,by simpa using hz⟩
    rw [← hx] at hz
    choose c hc using fun i => Two.exists_half (e x i) ((sq x).mp hz i)
    refine ⟨c, Subtype.ext ?_⟩
    change S.point (v c) = z
    rw [← hx, eq]
    intro i
    rw [hv]
    exact hc i
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hin,hsur⟩), Nat.card_fun, hnm]
  simp [Nat.card_eq_fintype_card, ZMod.card]

theorem dim_torsion [NumberField K] (facts : CitedAbelianVarietyFacts)
    (A : AbelianVariety K) :
    ∃ g : ℕ, topologicalKrullDim A.X.left = g ∧ Nat.card (twoPoints A) = 2 ^ (2 * g) := by
  obtain ⟨g, _, h, ht⟩ := (facts K A).homology
  obtain ⟨ρ, S, _⟩ := ht 2
  exact ⟨g, h, twoPoints_card S⟩

end NumberFieldES.Lie
#print axioms NumberFieldES.Lie.dim_torsion