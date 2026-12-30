import Challenge
/-! Semilinear Galois action and filtration zero. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Module Matrix PadicHodge TensorProduct
open MainClauses.ArithmeticGeometry.Ring
open scoped Classical TensorProduct
namespace NumberFieldES.PhiDescent
variable {p n : ℕ} [Fact p.Prime]
    {K L : PadicCoeffField p} {ρ : LRep p n}

abbrev DR (p : ℕ) [Fact p.Prime] := Qp p ⊗[ℤ_[p]] BdR p
abbrev DV (p n : ℕ) [Fact p.Prime] := Fin n → DR p
abbrev twistD (g : Γ p) : DR p →ₐ[Qp p] DR p := algClosureTensorMap (σD g)
abbrev barr (p : ℕ) [Fact p.Prime] : Qp p →+* DR p :=
  (Algebra.TensorProduct.includeRight.comp (W.fZ p)).toRingHom
abbrev Dact (ρ : LRep p n) (g : Γ p) := diagonalAction σD ρ g

lemma Drstable (a : Qp p) {x : DR p} (hx : x ∈ (deRhamFiltration p 0).baseChange (Qp p)) :
    barr p a * x ∈ (deRhamFiltration p 0).baseChange (Qp p) := by
  have laws := (Results.periodRings.1 p).2.2.1
  obtain ⟨y,hy,_⟩ := (laws.section_ _).mpr (rfl : W.fZ p = W.fZ p) a
  rw [Submodule.baseChange_eq_span] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨b,hb,rfl⟩ := ht
    apply Submodule.subset_span
    refine ⟨W.fZ p a * b, ?_,?_⟩
    · obtain ⟨c,hc⟩ := hb
      refine ⟨y*c,?_⟩
      rw [hy,hc,map_mul]
      simp
    · change 1 ⊗ₜ[ℤ_[p]] (W.fZ p a*b) = ((1 : Qp p) ⊗ₜ[ℤ_[p]] W.fZ p a) * (1 ⊗ₜ[ℤ_[p]] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  | zero => rw [mul_zero];exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add];exact Submodule.add_mem _ hx hy
  | smul b x _ hx => rw [mul_smul_comm];exact Submodule.smul_mem _ b hx

lemma Fstable (a : Qp p) (x : DV p n) (hx : x ∈ DeRhamFiltrationTensor p (Qp p) n 0) :
    barr p a • x ∈ DeRhamFiltrationTensor p (Qp p) n 0 := by
  intro i hi
  exact Drstable a (hx i hi)

lemma twistD_mul (g h : Γ p) (x : DR p) :
    twistD (g*h) x = twistD g (twistD h x) := by
  have laws := (Results.periodRings.1 p).2.2.1
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    change a ⊗ₜ[ℤ_[p]] σD (g*h) b = a ⊗ₜ[ℤ_[p]] σD g (σD h b)
    rw [laws.action_deRham.2.1]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]

lemma va (g : Γ p) (x : DV p n) :
    Dact ρ g x = (ρ g).val.map (algebraMap _ _) *ᵥ fun i => twistD g (x i) := rfl

lemma Dact_smul (g : Γ p) (a : Qp p) (d : DV p n) :
    Dact ρ g (barr p a • d) = barr p (g a) • Dact ρ g d := by
  have laws := (Results.periodRings.1 p).2.2.1
  have he : twistD g (barr p a) = barr p (g a) := by
    change (1 : Qp p) ⊗ₜ[ℤ_[p]] σD g (W.fZ p a) = 1 ⊗ₜ[ℤ_[p]] W.fZ p (g a)
    rw [laws.action_deRham.2.2]
  rw [va,va,← Matrix.mulVec_smul]
  congr 1
  funext i
  change twistD g (barr p a * d i) = barr p (g a) * twistD g (d i)
  rw [map_mul,he]

lemma Dact_mul (hr : IsRep K ρ) {g h : Γ p} (hg : g ∈ K.fixingSubgroup)
    (hh : h ∈ K.fixingSubgroup) (d : DV p n) :
    Dact ρ (g*h) d = Dact ρ g (Dact ρ h d) := by
  have tv (A : Matrix (Fin n) (Fin n) (Qp p)) (x : DV p n) (i : Fin n) :
      twistD g ((A.map (algebraMap _ _) *ᵥ x) i) =
      (A.map (algebraMap _ _) *ᵥ fun j => twistD g (x j)) i := by
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,map_sum,map_mul,AlgHom.commutes]
  rw [va,va,va, hr.mul g hg h hh, Units.val_mul,
      ← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      ← Matrix.mulVec_mulVec]
  congr 1
  funext i
  simp only [twistD_mul,tv]

end NumberFieldES.PhiDescent
#print axioms NumberFieldES.PhiDescent.Dact_mul
