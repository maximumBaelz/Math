import ESOrbitFixed
import ESPeriodScalar
/-! A fixed crystalline period from a line in the local Weil--Deligne representation. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Module Matrix TensorProduct PadicHodge
open MainClauses.ArithmeticGeometry.Ring
open scoped Classical TensorProduct
namespace NumberFieldES.PhiDescent
variable {p n : ℕ} [Fact p.Prime]
    {K L : PadicCoeffField p} {ρ : Γ p → GL (Fin n) (Qp p)}
    {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)} {N : Matrix (Fin n) (Fin n) (Qp p)}
    {τ : Γ p}


variable {f : ℕ} {g g₀ : Γ p} {a : Qp p}
  {b : (Fin n → Qp p) →ₗ[Qp p] Period p n}

lemma eig_orbit (C : Constants p) (I : Regular p) (laws : Laws p)
    (hfin : FiniteDimensional ℚ_[p] L) (hf : 0 < f)
    (hg₀ : HasDegree g₀ 1 0) (ha : a ∈ unramifiedPart L)
    (hf' : (g₀ ^ f) a = a)
    (horb : ∀ i : ℕ, 0 < i → i < f → (g₀ ^ i) a ∈ L ∧ (g₀ ^ i) a ≠ a)
    {x : Period p n} (hx : x ∈ stPart L ρ τ) (hx0 : x ≠ 0) (hfix : (F p n ^ f) x = x) :
    (∑ i ∈ Finset.range f, (F p n ^ i) x) ≠ 0 ∧
    F p n (∑ i ∈ Finset.range f, (F p n ^ i) x) = ∑ i ∈ Finset.range f, (F p n ^ i) x := by
  obtain ⟨z,hz⟩ := (C.semistable L hfin).2 a ha
  let c := crisToSt p z
  have hc : semistableRingToDeRhamRing p c = W.fZ p a :=
    (laws.toDeRham_cris.2 z).trans hz
  have hit (i : ℕ) : semistableRingToDeRhamRing p (φS^[i] c) = W.fZ p ((g₀^i) a) := by
    induction i with
    | zero => simpa using hc
    | succ i ih =>
      rw [Function.iterate_succ_apply',pow_succ']
      exact C.frobenius.2 g₀ hg₀ _ _ ih
  have hp : φS^[f] c = c := by
    apply I.1
    rw [hit,hf',hc]
  apply orbit_fixed (F p n) (scalar n c) hf x hx0 hfix (τ a) (part_scalar hx a ha.1 c hc)
  intro i hi hif
  obtain ⟨hm,hn⟩ := horb (f-i) (by omega) (by omega)
  refine ⟨τ ((g₀^(f-i)) a), fun he => hn (τ.injective he.symm),?_⟩
  have he := congrArg ((F p n)^i) (part_scalar hx _ hm _ (hit _))
  rw [phi_mul_pow, ← Function.iterate_add_apply, show i + (f-i) = f from by omega,
      hp, map_smul] at he
  exact he

/-- An invariant Weil line in ker N yields a nonzero fixed period.
The period is built by summing its Frobenius orbit. -/
theorem fixed_period (C : Constants p) (I : Regular p) (laws : Laws p)
    (adm : Admissibility L ρ) (spl : IsSplitting K ρ L)
    (wd : IsFontaineWeilDeligneWith K ρ r N L τ b)
    (hf : 0 < f) (hg : g ∈ L.fixingSubgroup) (hgd : HasDegree g f 0)
    (hg₀ : HasDegree g₀ 1 0) (ha : a ∈ unramifiedPart L)
    (hf' : (g₀ ^ f) a = a)
    (horb : ∀ i : ℕ, 0 < i → i < f → (g₀ ^ i) a ∈ L ∧ (g₀ ^ i) a ≠ a)
    {y : Fin n → Qp p} (hy : y ≠ 0) (hyN : N *ᵥ y = 0) (hyr : r g *ᵥ y = y) :
    ∃ d ∈ FontaineDst L ρ, d ≠ 0 ∧ mono p (Qp p) n d = 0 ∧
      semistableFrobenius p (Qp p) n d = d := by
  have hx : b y ∈ stPart L ρ τ := wd.range_eq ▸ LinearMap.mem_range_self b y
  have hx0 : b y ≠ 0 := fun h => hy (wd.injective (h.trans b.map_zero.symm))
  have hd : b y ∈ FontaineDst L ρ := (Submodule.mem_inf.mp hx).1
  have hg' : g ∈ K.fixingSubgroup := IntermediateField.fixingSubgroup_le spl.le hg
  have hfix : (F p n ^ f) (b y) = b y := by
    have he := wd.weil_eq g hg' f 0 hgd y
    rw [pow_zero,Module.End.one_apply,hyr] at he
    have hδ : diagonalAction σS ρ g (b y) = b y :=
      by
        simp only [FontaineDst,D,Submodule.mem_iInf] at hd
        exact hd g hg
    exact he.symm.trans hδ
  obtain ⟨hne,hφ⟩ := eig_orbit C I laws spl.finite hf hg₀ ha hf' horb hx hx0 hfix
  refine ⟨_, ?_, hne, ?_, hφ⟩
  · apply Submodule.sum_mem
    intro i hmem
    clear hmem
    induction i with
    | zero => simpa using hd
    | succ i ih =>
      rw [pow_succ',Module.End.mul_apply]
      exact adm.isocrystal.1.phi _ ih
  · rw [map_sum]
    apply Finset.sum_eq_zero
    intro i hmem
    clear hmem
    induction i with
    | zero => rw [pow_zero,Module.End.one_apply,wd.mono_eq,hyN,map_zero]
    | succ i ih =>
      rw [pow_succ',Module.End.mul_apply]
      have he := congrArg (fun t : Module.End (Qp p) (Period p n) => t ((F p n ^ i) (b y)))
        adm.isocrystal.2.2.2.1
      simp only [Module.End.mul_apply,LinearMap.smul_apply,ih,map_zero,smul_zero] at he
      exact he
end NumberFieldES.PhiDescent
#print axioms NumberFieldES.PhiDescent.fixed_period
