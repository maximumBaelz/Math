import ESFixedPeriod
import ESFrobeniusRoot
/-! Constructing a nonzero fixed period from a finite Frobenius orbit. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Module Matrix PadicHodge IntermediateField
open MainClauses.ArithmeticGeometry.Ring
open scoped Classical TensorProduct
namespace NumberFieldES.PhiDescent

variable {p n f m : ℕ} [Fact p.Prime]
    {K L : PadicCoeffField p} {ρ : Γ p → GL (Fin n) (Qp p)}
    {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)} {N : Matrix (Fin n) (Fin n) (Qp p)}
    {g : Γ p}

theorem restrict_rep (hr : IsRep K ρ) (hl : K ≤ L) (hfin : FiniteDimensional ℚ_[p] L) :
    IsRep L ρ :=
  ⟨hfin,fun a ha b hb => hr.mul a (fixingSubgroup_le hl ha) b (fixingSubgroup_le hl hb),
    hr.continuous.mono (fixingSubgroup_le hl)⟩

theorem restrict_ss (hr : IsRep K ρ) (hs : IsSemistable K ρ)
    (hl : K ≤ L) (hfin : FiniteDimensional ℚ_[p] L) : IsSemistable L ρ := by
  have A := (Results.periodRings.2 p n K ρ hr).1
  have B := (Results.periodRings.2 p n L ρ (restrict_rep hr hl hfin)).1
  apply B.semistable.1.mpr
  apply top_unique
  rw [← A.semistable.1.mp hs]
  apply Submodule.span_mono
  intro d hd
  change d ∈ FontaineDst K ρ at hd
  change d ∈ FontaineDst L ρ
  simp only [FontaineDst,D,Submodule.mem_iInf] at hd ⊢
  exact fun g hg => hd g (fixingSubgroup_le hl hg)

theorem full_extension (hr : IsRep K ρ) (h : IsSplitting K ρ L)
    (hf : 0 < f) (hg : g ∈ L.fixingSubgroup) (hgd : HasDegree g f 0) :
    ∃ (L' : PadicCoeffField p) (a : Qp p), IsSplitting K ρ L' ∧ L ≤ L' ∧
      g ∈ L'.fixingSubgroup ∧ IsPrimitiveRoot a (p^f-1) ∧ a ∈ L' := by
  have hne : 0 < p^f-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt hf.ne')
  let : NeZero (p^f-1) := ⟨hne.ne'⟩
  let : NeZero ((p^f-1 : ℕ) : Qp p) := ⟨Nat.cast_ne_zero.mpr hne.ne'⟩
  obtain ⟨a,ha⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) (p^f-1)
  let Y := IntermediateField.adjoin ℚ_[p] ({a} : Set (Qp p))
  let X : PadicCoeffField p := L ⊔ Y
  have hLX : L ≤ X := le_sup_left
  have hYX : Y ≤ X := le_sup_right
  have haX : a ∈ X := hYX (IntermediateField.mem_adjoin_simple_self _ _)
  have hgX : g ∈ X.fixingSubgroup := by
    unfold X
    rw [fixingSubgroup_sup]
    refine ⟨hg,?_⟩
    apply (IntermediateField.mem_fixingSubgroup_iff Y g).mpr
    intro z hz
    unfold Y at hz
    induction hz using IntermediateField.adjoin_induction with
    | mem z hz =>
      rw [show z = a from Set.mem_singleton_iff.mp hz]
      rw [on_root hf ha.pow_eq_one hgd]
      calc
        _ = a ^ (p^f-1+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p^f)]
        _ = a := by rw [pow_succ,ha.pow_eq_one,one_mul]
    | algebraMap x => exact g.commutes x
    | add _ _ _ _ hx hy => rw [map_add,hx,hy]
    | inv _ _ hx => rw [map_inv₀,hx]
    | mul _ _ _ _ hx hy => rw [map_mul,hx,hy]
  have hfin : FiniteDimensional ℚ_[p] X := by
    let := h.finite
    let : FiniteDimensional ℚ_[p] Y :=
      IntermediateField.adjoin.finiteDimensional ((Algebra.IsAlgebraic.isAlgebraic a).isIntegral)
    exact IntermediateField.finiteDimensional_sup _ _
  refine ⟨X,a,⟨h.le.trans hLX,hfin,?_,restrict_ss (restrict_rep hr h.le h.finite)
    h.semistable hLX hfin⟩,hLX,hgX,ha,haX⟩
  intro t ht
  have hX : X ≤ X.comap t.toAlgHom := by
    apply sup_le
    · intro z hz
      exact hLX (h.normal t ht z hz)
    · apply IntermediateField.adjoin_simple_le_iff.mpr
      change t a ∈ X
      obtain ⟨i,_,hi⟩ := ha.eq_pow_of_pow_eq_one (ξ := t a)
        (by rw [← map_pow, ha.pow_eq_one,map_one])
      rw [← hi]
      exact pow_mem haX i
  exact fun _ hz => hX hz

lemma degree_pow (h : HasDegree g f 0) (i : ℕ) : HasDegree (g^i) (f*i) 0 := by
  intro x hx
  rw [pow_zero,pow_one]
  induction i with
  | zero => simp
  | succ i ih =>
    have ha := h (x ^ p ^ (f*i))
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx)
    rw [pow_zero,pow_one,← pow_mul,← pow_add] at ha
    have hb : ‖g ((g ^ i) x) - g (x ^ p ^ (f*i))‖ < 1 := by
      rw [← map_sub, (isometry_gal g).norm_map_of_map_zero (map_zero g)]
      exact ih
    rw [Nat.mul_succ, pow_succ',AlgEquiv.mul_apply]
    simpa only [sub_add_sub_cancel] using
      (PadicAlgCl.isNonarchimedean p _ _).trans_lt (max_lt hb ha)

lemma power_fixes (hl : FiniteDimensional ℚ_[p] L) (g : Γ p) :
    ∃ n : ℕ, 0 < n ∧ g ^ n ∈ L.fixingSubgroup := by
  let u : ℕ → (L →ₐ[ℚ_[p]] Qp p) := fun i => (g ^ i).toAlgHom.comp L.val
  obtain ⟨i, j, hij, he⟩ : ∃ i j : ℕ, i < j ∧ u i = u j := by
    obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite u
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, he⟩
    · exact ⟨j, i, h, he.symm⟩
  refine ⟨j - i, Nat.sub_pos_of_lt hij, (IntermediateField.mem_fixingSubgroup_iff _ _).mpr ?_⟩
  intro x hx
  apply (g ^ i).injective
  change ((g ^ i) * (g ^ (j - i))) x = (g ^ i) x
  rw [← pow_add, Nat.add_sub_of_le hij.le]
  exact DFunLike.congr_fun he.symm ⟨x, hx⟩

lemma power_eigen (hr : IsRep K ρ) (hw : IsFontaineWeilDeligne K ρ r N)
    (hl : FiniteDimensional ℚ_[p] L)
    (hg : g ∈ K.fixingSubgroup) (hf : 0 < f) (hgd : HasDegree g f 0) (hm : 0 < m)
    {y : Fin n → Qp p} (he : (r g)^m *ᵥ y = y) :
    ∃ g' ∈ L.fixingSubgroup, ∃ j : ℕ, 0 < j ∧ HasDegree g' j 0 ∧ r g' *ᵥ y = y := by
  have laws := (Results.periodRings.2 p n K ρ hr).2.2.1.laws r N hw
  have hp (i : ℕ) (hi : 0 < i) : r (g^i) = (r g)^i := by
    induction i,hi using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      rw [pow_succ, pow_succ, (laws.2.2 _ (K.fixingSubgroup.pow_mem hg i)
        _ _ (degree_pow hgd i)).2 g hg _ _ hgd, ih]
  obtain ⟨j,hj,hfix⟩ := power_fixes hl (g^m)
  refine ⟨g ^ (m*j),by rw [pow_mul];exact hfix,_,Nat.mul_pos hf (Nat.mul_pos hm hj),
    degree_pow hgd _, ?_⟩
  rw [hp _ (Nat.mul_pos hm hj),pow_mul]
  clear hfix hj
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,← Matrix.mulVec_mulVec, he, ih]

/-- When a line in ker N is fixed by a positive power of Frobenius, a
nonzero crystalline Frobenius-fixed period exists after a finite extension.
The construction does not assume trivial inertia for the supplied line. -/
theorem period_of_orbit (hr : IsRep K ρ) (hw : IsFontaineWeilDeligne K ρ r N)
    (ho : ∃ g ∈ K.fixingSubgroup, ∃ f m : ℕ, 0 < f ∧ HasDegree g f 0 ∧ 0 < m ∧
      ∃ y : Fin n → Qp p, y ≠ 0 ∧ N *ᵥ y = 0 ∧ (r g)^m *ᵥ y = y) :
    ∃ L, IsSplitting K ρ L ∧ ∃ d ∈ FontaineDst L ρ, d ≠ 0 ∧ mono p (Qp p) n d = 0 ∧
      semistableFrobenius p (Qp p) n d = d := by
  obtain ⟨g,hg,f,m,hf,hgd,hm,y,hy,hN,he⟩ := ho
  obtain ⟨L,_,_,hs,_⟩ := show IsFontaineWeilDeligne K ρ r N from hw
  obtain ⟨g',hg',j,hj,hgd',he'⟩ := power_eigen hr hw hs.finite hg hf hgd hm he
  obtain ⟨X,a,spl,_,hgX,ha,haX⟩ := full_extension hr hs hj hg' hgd'
  obtain ⟨_,_,laws,_,C,I⟩ := Results.periodRings.1 p
  obtain ⟨g₀,hg₀⟩ := C.frobenius.1
  obtain ⟨hu,hper,horb⟩ := full_orbit hj ha hg₀ haX
  have hd := (Results.periodRings.2 p n K ρ hr).2.2.1
  obtain ⟨b,hb⟩ := hd.choices r N hw X 1 spl
  have A := (Results.periodRings.2 p n X ρ (restrict_rep hr spl.le spl.finite)).1
  exact ⟨X,spl,fixed_period C I laws A spl hb hj hgX hgd' hg₀ hu hper horb hy hN he'⟩

end NumberFieldES.PhiDescent
#print axioms NumberFieldES.PhiDescent.period_of_orbit
