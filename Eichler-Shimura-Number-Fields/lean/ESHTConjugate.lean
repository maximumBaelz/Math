import Challenge
/-! Transport of Hodge--Tate spaces under conjugation. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Module Matrix PadicHodge TensorProduct
open scoped Classical TensorProduct
namespace NumberFieldES.PhiDescent

variable {p n : ℕ} [Fact p.Prime]

abbrev U (p : ℕ) [Fact p.Prime] := Qp p ⊗[ℚ_[p]] ℂ_[p]
abbrev twist (g : Γ p) : U p →ₐ[Qp p] U p := algClosureTensorMap (σCa g)

lemma σcont (g : Γ p) : Continuous (σC g) := by
  apply Isometry.continuous
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub,norm_σC]

lemma σmul (g h : Γ p) (x : ℂ_[p]) : σC (g*h) x = σC g (σC h x) := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (σcont _) ((σcont _).comp (σcont _))
  | ih a => rw [σC_coe,σC_coe,σC_coe,AlgEquiv.mul_apply]

lemma σone (x : ℂ_[p]) : σC 1 x = x := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (σcont _) continuous_id
  | ih a => rw [σC_coe]; rfl

lemma twist_pure (g : Γ p) (z : Qp p) (a : ℂ_[p]) :
    twist g (z ⊗ₜ[ℚ_[p]] a) = z ⊗ₜ[ℚ_[p]] σC g a := rfl

lemma twist_mul (g h : Γ p) (x : U p) :
    twist (g*h) x = twist g (twist h x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => rw [twist_pure,twist_pure,twist_pure,σmul]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]

lemma twist_one (x : U p) : twist (1 : Γ p) x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => rw [twist_pure,σone]
  | add a b ha hb => rw [map_add,ha,hb]

lemma eps_conj (τ g : Γ p) : epsL (τ * g * τ⁻¹) = epsL g := by
  unfold epsL
  congr 1
  change cyclotomicCharacter (Qp p) p (τ.toRingEquiv * g.toRingEquiv * τ.toRingEquiv⁻¹) = _
  rw [map_mul,map_mul,map_inv,mul_comm _ (cyclotomicCharacter _ _ g.toRingEquiv),
      mul_assoc,mul_inv_cancel,mul_one]

lemma twist_vec (τ : Γ p) (A : Matrix (Fin n) (Fin n) (Qp p)) (x : Fin n → U p)
    (i : Fin n) : twist τ ((A.map (algebraMap _ _) *ᵥ x) i) =
      (A.map (algebraMap _ _) *ᵥ fun j => twist τ (x j)) i := by
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,map_sum,map_mul,AlgHom.commutes]


lemma transported {H J : Subgroup (Γ p)} {ρ ρ' : LRep p n} {γ γ' : Γ p} (τ : Γ p)
    (hH : ∀ g, τ * g * τ⁻¹ ∈ J ↔ g ∈ H)
    (hρ : ∀ g, ρ' (τ * g * τ⁻¹) = ρ g) (hγ : ∀ a, γ' (τ a) = γ a)
    {i : ℤ} {x : Fin n → U p} (hx : x ∈ HodgeTateSpace H ρ γ i) :
    (fun j => twist τ (x j)) ∈ HodgeTateSpace J ρ' γ' i := by
  constructor
  · intro s hs
    obtain ⟨g,rfl⟩ : ∃ g : Γ p, τ * g * τ⁻¹ = s := ⟨τ⁻¹ * s * τ, by group⟩
    rw [hρ, eps_conj]
    funext j
    have he := congrArg (twist τ) (congrFun (hx.1 g ((hH g).mp hs)) j)
    rw [Pi.smul_apply,map_smul,twist_vec] at he
    have hh (l : Fin n) : twist (τ * g * τ⁻¹) (twist τ (x l)) =
        twist τ (twist g (x l)) := by
      rw [←twist_mul,←twist_mul,inv_mul_cancel_right]
    simp only [Pi.smul_apply]
    change ((epsL g ^ i : (Qp p)ˣ) : Qp p) • ((ρ g).val.map (algebraMap _ (U p)) *ᵥ fun l => twist (τ*g*τ⁻¹) (twist τ (x l))) j = _
    simp only [hh]
    exact he
  · intro a ha j
    obtain ⟨b,rfl⟩ := τ.surjective a
    have hb (g : Γ p) (hg : g ∈ H) : g b = b := by
      apply τ.injective
      have he := ha (τ*g*τ⁻¹) ((hH g).mpr hg)
      change τ (g (τ.symm (τ b))) = τ b at he
      rwa [τ.symm_apply_apply] at he
    have he := congrArg (twist τ) (hx.2 b hb j)
    rw [map_smul,map_mul,twist_pure,σC_coe] at he
    rw [hγ]
    exact he

theorem ht_conj (H : Subgroup (Γ p)) (ρ : LRep p n) (τ : Γ p) (h : Multiset ℤ) :
    HasHT H ρ τ h ↔ HasHT (H.map (MulAut.conj τ).toMonoidHom)
      (fun g => ρ (τ⁻¹ * g * τ)) 1 h := by
  let J := H.map (MulAut.conj τ).toMonoidHom
  let ρ' : LRep p n := fun g => ρ (τ⁻¹ * g * τ)
  have hH (g : Γ p) : τ * g * τ⁻¹ ∈ J ↔ g ∈ H := by
    exact Subgroup.mem_map_iff_mem (f := (MulAut.conj τ).toMonoidHom) (MulAut.conj τ).injective
  have hJ (g : Γ p) : τ⁻¹ * g * (τ⁻¹)⁻¹ ∈ H ↔ g ∈ J := by
    rw [← hH,show τ * (τ⁻¹ * g * (τ⁻¹)⁻¹) * τ⁻¹ = g from by group]
  have hρ (g : Γ p) : ρ' (τ*g*τ⁻¹) = ρ g := by
    unfold ρ'
    congr 1
    group
  have hρ' (g : Γ p) : ρ (τ⁻¹*g*(τ⁻¹)⁻¹) = ρ' g := by rw [inv_inv]
  have he (i : ℤ) : finrank (Qp p) (HodgeTateSpace H ρ τ i) =
      finrank (Qp p) (HodgeTateSpace J ρ' 1 i) := by
    let e : HodgeTateSpace H ρ τ i ≃ₗ[Qp p] HodgeTateSpace J ρ' 1 i := {
      toFun := fun x => ⟨_,transported (γ' := 1) τ hH hρ (fun _ => rfl) x.property⟩
      invFun := fun x => ⟨_,transported (γ' := τ) τ⁻¹ hJ hρ' (fun a => τ.apply_symm_apply a) x.property⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext j
        change twist τ⁻¹ (twist τ (x.val j)) = x.val j
        rw [← twist_mul, inv_mul_cancel, twist_one]
      right_inv := by
        intro x
        apply Subtype.ext
        funext j
        change twist τ (twist τ⁻¹ (x.val j)) = x.val j
        rw [← twist_mul,mul_inv_cancel,twist_one]
      map_add' := fun x y => Subtype.ext (funext fun j => map_add (twist τ) (x.val j) (y.val j))
      map_smul' := fun c x => Subtype.ext (funext fun j => map_smul (twist τ) c (x.val j)) }
    exact e.finrank_eq
  unfold HasHT
  exact forall_congr' fun i => by rw [he]

theorem ht_fld (L : PadicCoeffField p) (ρ : LRep p n) (τ : Γ p) (h : Multiset ℤ) :
    HasHT L.fixingSubgroup ρ τ h ↔ HasHT (L.map τ.toAlgHom).fixingSubgroup
      (fun g => ρ (τ⁻¹ * g * τ)) 1 h := by
  have hm : (L.map τ.toAlgHom).fixingSubgroup =
      L.fixingSubgroup.map (MulAut.conj τ).toMonoidHom := by
    ext s
    obtain ⟨g,rfl⟩ : ∃ g : Γ p, (MulAut.conj τ) g = s := (MulAut.conj τ).surjective s
    rw [show (MulAut.conj τ) g ∈ L.fixingSubgroup.map (MulAut.conj τ).toMonoidHom ↔
        g ∈ L.fixingSubgroup from Subgroup.mem_map_iff_mem
        (f := (MulAut.conj τ).toMonoidHom) (MulAut.conj τ).injective,
        IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro H x hx
      have he := H (τ x) ((IntermediateField.mem_map _).mpr ⟨_,hx,rfl⟩)
      change τ (g (τ.symm (τ x))) = τ x at he
      rw [τ.symm_apply_apply] at he
      exact τ.injective he
    · intro H y hy
      obtain ⟨x,hx,rfl⟩ := (IntermediateField.mem_map _).mp hy
      change τ (g (τ.symm (τ x))) = τ x
      rw [τ.symm_apply_apply,H x hx]
  rw [hm]
  exact ht_conj _ _ _ _

end NumberFieldES.PhiDescent
#print axioms NumberFieldES.PhiDescent.ht_conj
#print axioms NumberFieldES.PhiDescent.ht_fld
