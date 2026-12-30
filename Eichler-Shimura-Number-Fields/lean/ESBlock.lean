import Def03
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Matrix
open scoped Classical
namespace NumberFieldES.Definite
open NumberFieldES.Rosati
variable {D F : Type} [Ring D] [Field F] {J : D → D}

abbrev Square (F : Type) := Fin 2 → Fin 2 → F
def first (U : Two F) (x : Square F) : Square F := fun i j => ∑ k, U i k * x k j
def second (U : Two F) (x : Square F) : Square F := fun i => U *ᵥ x i
def δ (i j : Fin 2) : Square F := fun a b => if a = i ∧ b = j then 1 else 0

theorem δ_sum (x : Square F) : x = ∑ s, ∑ j, x j s • δ j s := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [δ,Pi.smul_apply,Finset.sum_apply,ite_and]
theorem first_single (U : Two F) (i r : Fin 2) :
    first U (δ i r) = ∑ k, U k i • δ k r := by
  ext a b
  simp [first,δ,Pi.smul_apply,Finset.sum_apply,ite_and]
theorem second_single (U : Two F) (i r : Fin 2) :
    second U (δ i r) = ∑ k, U k r • δ i k := by
  ext a b
  by_cases h : a = i <;> simp [second,Matrix.mulVec,dotProduct,δ,Pi.smul_apply,Finset.sum_apply,h]

theorem mk_block {G : Type} (b : LinearMap.BilinForm F (Square F))
    (hsk : ∀ x y, b x y = - b y x)
    (hnd : ∀ y, (∀ x, b x y = 0) → y = 0)
    (ρ : D →+* Two F) (hs : Submodule.span F (Set.range ρ) = ⊤)
    (ha : ∀ d x y, b (first (ρ d) x) y = b x (first (ρ (J d)) y))
    (t : G → Two F) (c : G → F)
    (hg : ∀ g x y, b (second (t g) x) (second (t g) y) = c g * b x y) :
    ∃ P : Block D F J, ∀ g, P.Similitude (t g) (c g) := by
  let B (r s : Fin 2) : Two F := Matrix.of fun i j => b (δ i r) (δ j s)
  have sk (r s : Fin 2) : B r s = -(B s r)ᵀ := by ext i j; exact hsk _ _
  have adj (r s : Fin 2) (d : D) : (ρ d)ᵀ * B r s = B r s * ρ (J d) := by
    ext i j
    have h := ha d (δ i r) (δ j s)
    rw [first_single,first_single] at h
    simpa [map_sum,LinearMap.sum_apply,LinearMap.smul_apply,B,Matrix.mul_apply,mul_comm] using h
  have nd (x : Square F) (hx : ∀ r, ∑ s, B r s *ᵥ x s = 0) : x = 0 := by
    let y : Square F := fun i j => x j i
    have single (i r : Fin 2) : b (δ i r) y = 0 := by
      rw [δ_sum y]
      simpa only [Finset.sum_apply, Matrix.mulVec, dotProduct, B, y, Matrix.of_apply, map_sum, map_smul, smul_eq_mul, Pi.zero_apply, mul_comm] using congrFun (hx r) i
    have h : y = 0 := by
      apply hnd
      intro z
      rw [δ_sum z]
      simp [LinearMap.smul_apply,single]
    ext i j
    exact congrFun (congrFun h j) i
  refine ⟨⟨ρ,hs,B,sk,adj,nd⟩, ?_⟩
  intro g r s
  change (∑ k, ∑ l, (t g k r * t g l s) • B k l) = c g • B r s
  ext i j
  have h := hg g (δ i r) (δ j s)
  rw [second_single,second_single] at h
  simpa [B,map_sum,LinearMap.sum_apply,LinearMap.smul_apply,Matrix.sum_apply,
    Matrix.smul_apply,Finset.mul_sum,mul_assoc,mul_add] using h

end NumberFieldES.Definite
#print axioms NumberFieldES.Definite.mk_block
