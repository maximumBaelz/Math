import IntegralStageB
/-! A split uniformizing group and its period lattice. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open NumberField Matrix Module CategoryTheory AlgebraicGeometry MonObj
open MainClauses.AbelianCuspForms
open CharactersWithLocalConditions (Fld Qb)
open scoped Classical TensorProduct
namespace NumberFieldES.Uniformization

/-- The part of split Raynaud uniformization used below. The period basis has
size r. The last two fields record the points of the split torus killed by ℓ,
without prescribing any relation between r and the dimension of A. -/
structure Cover (A U : Type) [Group A] [AddCommGroup U] (r ℓ : ℕ) where
  π : U → A
  add : ∀ u v, π (u+v) = π u * π v
  periods : (Fin r → ℤ) →+ U
  inj : Function.Injective periods
  exact : ∀ u, π u = 1 ↔ ∃ z, periods z = u
  div : ∀ u : U, ∃ v : U, ℓ • v = u
  torus : (Fin r → ZMod ℓ) ↪ U
  killed : ∀ t, ℓ • torus t = 0

namespace Cover
variable {A U : Type} [Group A] [AddCommGroup U] {r ℓ : ℕ}
    (C : Cover A U r ℓ)
theorem zero : C.π 0 = 1 := (C.exact _).mpr ⟨0,C.periods.map_zero⟩

theorem power (n : ℕ) (x : U) : C.π (n • x) = C.π x ^ n := by
  induction n with
  | zero => rw [zero_smul, C.zero, pow_zero]
  | succ n ih => rw [succ_nsmul, C.add, ih, pow_succ]

theorem fiber (x y : U) (h : C.π x = C.π y) : ∃ z, C.periods z = x-y := by
  apply (C.exact _).mp
  apply mul_right_cancel (b := C.π y)
  rw [← C.add, sub_add_cancel, _root_.one_mul, h]

variable [Fact ℓ.Prime]

private def liftZ (a : Fin r → ZMod ℓ) : Fin r → ℤ := fun i => (a i).val

private lemma period_diff (a b : Fin r → ZMod ℓ) (z : Fin r → ℤ)
    (h : liftZ a - liftZ b = ℓ • z) : a = b := by
  funext i
  have hi := congrArg (fun t : ℤ => (t : ZMod ℓ)) (congrFun h i)
  simp only [Pi.sub_apply, Pi.smul_apply, liftZ, Int.cast_sub, Int.cast_natCast,
    ZMod.natCast_zmod_val, nsmul_eq_mul, Int.cast_mul, ZMod.natCast_self, zero_mul] at hi
  exact sub_eq_zero.mp hi

include C in
/-- Independent torsion from dividing periods and from the split torus. -/
theorem independent :
    Nonempty (((Fin r → ZMod ℓ) × (Fin r → ZMod ℓ)) ↪ {a : A // a ^ ℓ = 1}) := by
  choose d hd using fun a : Fin r → ZMod ℓ => C.div (C.periods (liftZ a))
  let f (p : (Fin r → ZMod ℓ) × (Fin r → ZMod ℓ)) := d p.1 + C.torus p.2
  have hf (a b : Fin r → ZMod ℓ) : ℓ • f (a,b) = C.periods (liftZ a) := by
    change ℓ • (d a + C.torus b) = _
    rw [smul_add, hd, C.killed, add_zero]
  have ht (p) : C.π (f p) ^ ℓ = 1 := by
    rcases p with ⟨a,b⟩
    rw [← C.power, hf]
    exact (C.exact _).mpr ⟨_,rfl⟩
  refine ⟨⟨fun p => ⟨C.π (f p), ht p⟩, ?_⟩⟩
  rintro ⟨a,t⟩ ⟨b,s⟩ e
  obtain ⟨z,hz⟩ := C.fiber (f (a,t)) (f (b,s)) (congrArg Subtype.val e)
  have hh : liftZ a - liftZ b = ℓ • z := by
    apply C.inj
    rw [map_sub, map_nsmul, hz, smul_sub, hf, hf]
  have hab := period_diff a b z hh
  subst b
  have hz0 : z = 0 := by
    rw [sub_self, eq_comm] at hh
    exact (smul_eq_zero.mp hh).resolve_left (Fact.out : ℓ.Prime).ne_zero
  rw [hz0, map_zero, eq_comm, sub_eq_zero] at hz
  have hts : t = s := C.torus.injective (add_left_cancel hz)
  rw [hts]

include C in
theorem twice_le {N : ℕ} (e : {a : A // a ^ ℓ = 1} ↪ (Fin N → ZMod ℓ)) :
    2 * r ≤ N := by
  obtain ⟨f⟩ := C.independent
  have hb := Nat.card_le_card_of_injective _ (f.trans e).injective
  rw [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.card_fun,
      Nat.card_zmod, Nat.card_fin, ← pow_add, ← two_mul] at hb
  exact (Nat.pow_le_pow_iff_right (Fact.out : ℓ.Prime).one_lt).mp hb

/-- Uniqueness of additive lifts, using the absence of nonzero infinitely
ℓ-divisible periods. -/
theorem lift_ext (f g : Module.End ℤ U) (h : ∀ x, C.π (f x) = C.π (g x)) :
    f = g := by
  have divisible (x : U) (n : ℕ) : ∃ y : U, ℓ^n • y = x := by
    induction n with
    | zero => exact ⟨x, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨z, hz⟩ := C.div y
      exact ⟨z, by rw [pow_succ, mul_smul, hz, hy]⟩
  ext x
  obtain ⟨z,hz⟩ := C.fiber _ _ (h x)
  have hz0 : z = 0 := by
    funext i
    let n := (z i).natAbs
    obtain ⟨y, hy⟩ := divisible x n
    obtain ⟨t,ht⟩ := C.fiber _ _ (h y)
    have he : z = ℓ^n • t := by
      apply C.inj
      rw [hz, map_nsmul, ht, smul_sub, ← map_nsmul f, ← map_nsmul g, hy]
    have hd : ((ℓ^n : ℕ) : ℤ) ∣ z i := ⟨t i, by
      simpa only [Pi.smul_apply, nsmul_eq_mul] using congrFun he i⟩
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    rw [Int.natAbs_natCast]
    exact (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (Fact.out : ℓ.Prime).two_le n)
  rw [hz0, map_zero, eq_comm, sub_eq_zero] at hz
  exact hz

end Cover
end NumberFieldES.Uniformization
