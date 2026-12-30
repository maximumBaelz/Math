import ESClassField
import Project03
import ESFibre

/-! Construct the common-fibre record from data about the whole Tate space.
No injectivity on a single two-dimensional factor is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Module Matrix
open scoped Classical
namespace NumberFieldES.Block

/-- One finite extension defines all the endomorphisms needed in the proof. -/
theorem common_power {R : Type} [Ring R] [Algebra ℚ R] [FiniteDimensional ℚ R]
    (j : R) (local_def : ∀ x : R, ∃ k : ℕ, 0 < k ∧ Commute x (j^k)) :
    ∃ k : ℕ, 0 < k ∧ ∀ x : R, Commute x (j^k) := by
  let b := Module.finBasis ℚ R
  choose n hpos h using fun i => local_def (b i)
  let k := ∏ i, n i
  refine ⟨k, Finset.prod_pos (fun i _ => hpos i), ?_⟩
  intro x
  have hb (i) : Commute (b i) (j ^ k) := by
    obtain ⟨m,hm⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    dsimp [k]
    rw [hm,pow_mul]
    exact (h i).pow_right m
  rw [← b.sum_repr x]
  exact Commute.sum_left _ _ _ (fun i _ => (hb i).smul_left _)

structure Realization (E Ω D S R Γ V : Type) [Field E] [NumberField E] [Field Ω] [CharZero Ω]
    [Algebra E Ω] [Group Γ] [DivisionRing D] [CharZero D] [Algebra E D]
    [Ring S] [Algebra ℚ S] [Ring R] [Algebra E R] [Algebra ℚ R]
    [AddCommGroup V] [Module Ω V] [Module ℚ V] [IsScalarTower ℚ Ω V]
    (H : CSA.{0,0} ℚ) (q : ℕ) where
  d : D →ₐ[ℚ] S
  u : R →ₐ[ℚ] S
  injU : Function.Injective u
  commutes : ∀ x y, Commute (d x) (u y)
  divH : ∀ x : H, x ≠ 0 → ∃ y, y * x = 1
  act : S →ₗ[ℚ] Module.End Ω V
  faithful : Function.Injective (act.liftBaseChange Ω)
  blocks : (E →ₐ[ℚ] Ω) → (R →ₗ[ℚ] Mat Ω)
  weight : ∀ τ (e : E) (x : R), blocks τ (e • x) = τ e • blocks τ x
  incl : (E →ₐ[ℚ] Ω) → Fin 2 → (Fin 2 → Ω) →ₗ[Ω] V
  spans : Submodule.span Ω {v | ∃ τ i x, incl τ i x = v} = ⊤
  read : ∀ τ i x y, act (u x) (incl τ i y) = incl τ i (blocks τ x *ᵥ y)
  r : R →ₐ[E] Mat Ω
  label : ∀ x, blocks (IsScalarTower.toAlgHom ℚ E Ω) x = r x
  X : Γ →* R
  faithful_descent : Function.Injective (u.toMonoidHom.comp X)
  j : R
  definition_field : ∀ x : S, ∃ k : ℕ, 0 < k ∧ Commute x (u j ^ k)
  tate : ∀ k : ℕ, 0 < k → (u j)^(2*k) = (q : S)^k →
    Nonempty (S ≃ₐ[ℚ] Matrix (Fin (2 * finrank ℚ E)) (Fin (2 * finrank ℚ E)) H)

variable {E Ω D S R Γ V : Type} [Field E] [NumberField E] [Field Ω] [CharZero Ω]
    [Algebra E Ω] [Group Γ] [DivisionRing D] [CharZero D] [Algebra E D]
    [Ring S] [Algebra ℚ S] [Ring R] [Algebra E R] [Algebra ℚ R] [IsScalarTower ℚ E R]
    [AddCommGroup V] [Module Ω V] [Module ℚ V] [IsScalarTower ℚ Ω V]
    {a b : ℚ} {ha : a ≠ 0} {hb : b ≠ 0} {q : ℕ}

def Realization.fibre [FiniteDimensional ℚ S]
    (A : Realization E Ω D S R Γ V (symbolCSA a b ha hb) q)
    (hd : finrank E D = 4) (det : ∀ x, (A.r (A.X x)).det = 1)
    (detj : (A.r A.j).det = q) :
    Fibre E Ω D S R Γ (symbolCSA a b ha hb) q where
  d := A.d
  u := A.u
  commute := A.commutes
  rankD := hd
  divD := fun x hx => ⟨x⁻¹,inv_mul_cancel₀ hx⟩
  divH := A.divH
  rankH := symbol_rank a b ha hb
  r := A.r
  base := faithful_from_full A.u.toLinearMap A.injU A.act A.faithful A.blocks A.weight
    A.incl A.spans A.read A.r.toLinearMap A.label
  X := A.X
  inj := fun _ _ h => A.faithful_descent (congrArg A.u h)
  det := det
  j := A.j
  detj := detj
  extension := by
    obtain ⟨k,hk,h⟩ := common_power _ A.definition_field
    refine ⟨k,hk,fun x => A.injU ?_⟩
    rw [map_mul,map_mul,map_pow]
    exact h (A.u x)
  tate := by
    intro k hk eq
    apply A.tate k hk
    simpa only [map_pow,map_natCast] using congrArg A.u eq

end NumberFieldES.Block
#print axioms NumberFieldES.Block.Realization.fibre
