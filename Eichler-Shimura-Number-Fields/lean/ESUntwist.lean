import ArbitraryES

/-!
# Removing the motivic normalization

For a Weil–Deligne representation with zero monodromy, the parameter is
obtained from its Weil character. Tensoring by the unramified real norm
power translates every exponent by the same amount. At exponent one half
this cancels the shift defining the motivic normalization.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField
open CharactersWithLocalConditions (Fld G)
open WeilDeligneTheory
open AbelianMotives.ClassicalResults₂.WeightOneSystems (IsRec)
open MainClauses.ArithmeticGeometry.AbelianModularity (motivic)
open MainClauses.AbelianCuspForms (Place)
open AutomorphicTensorProduct (CF)
open scoped Classical

namespace NumberFieldES.Untwist

variable {n : ℕ}

/-- The three elementary facts about the degree map used by the twist. -/
structure DegreeLaws (x : Pt) : Prop where
  qpos : 1 < x.q
  add : ∀ u v : x.W, deg x.k x.P (u * v : x.W) = deg x.k x.P u + deg x.k x.P v
  inertial : ∀ w : x.W, w.val ∈ LocalInertiaGroup x.k x.P → deg x.k x.P w = 0

variable (x : Pt)

private theorem q_ne_zero (hW : DegreeLaws x) :
    (GaloisComparison.qq x.k x.P : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hW.qpos))

theorem inertia_norm (hW : DegreeLaws x) (t : ℝ) (w : x.W)
    (h : w.val ∈ LocalInertiaGroup x.k x.P) :
    nrm x.k x.P t w.val = 1 := by
  rw [nrm, hW.inertial w h, Int.cast_zero, zero_mul, Complex.cpow_zero]

theorem nrm_add (hW : DegreeLaws x) (s t : ℝ) :
    nrm x.k x.P (↑(s + t) : ℂ) = nrm x.k x.P s * nrm x.k x.P t := by
  funext g
  rw [Pi.mul_apply, nrm, nrm, nrm, Complex.ofReal_add, mul_add, Complex.cpow_add _ _ (q_ne_zero x hW)]

def twist (hW : DegreeLaws x) (t : ℝ) (U : WeilDeligneRep₂ x.k x.P ℂ n) :
    WeilDeligneRep₂ x.k x.P ℂ n where
  ρ := {
    toFun := fun w => nrm x.k x.P t w • U.ρ w
    map_one' := by
      rw [inertia_norm x hW t 1 (Subgroup.one_mem _), one_smul, map_one]
    map_mul' := fun u v => by
      rw [nrm, nrm, nrm, hW.add u v, Int.cast_add, add_mul,
        Complex.cpow_add _ _ (q_ne_zero x hW), map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] }
  N := U.N
  smooth := by
    obtain ⟨N, hN, hu⟩ := U.smooth
    refine ⟨N, hN, fun w hw h' => ?_⟩
    change nrm x.k x.P t w • U.ρ w = 1
    rw [inertia_norm x hW t w hw, one_smul, hu w hw h']
  nil := U.nil
  rel := fun w => by
    change (nrm x.k x.P t w • U.ρ w) * U.N =
      _ • (U.N * (nrm x.k x.P t w • U.ρ w))
    rw [Matrix.smul_mul, U.rel, Matrix.mul_smul, smul_comm]

theorem twist_action (hW : DegreeLaws x) (t : ℝ) (U : WeilDeligneRep₂ x.k x.P ℂ n)
    (w : x.W) : (twist x hW t U).ρ w = nrm x.k x.P t w • U.ρ w := rfl

theorem twist_semisimple (hW : DegreeLaws x) (t : ℝ) (U : WeilDeligneRep₂ x.k x.P ℂ n)
    (h : U.IsFrobeniusSemisimple) : (twist x hW t U).IsFrobeniusSemisimple := by
  intro w hw
  have he : ((twist x hW t U).ρ w).mulVecLin =
      nrm x.k x.P t w • (U.ρ w).mulVecLin := by
    rw [twist_action]
    exact LinearMap.ext (Matrix.smul_mulVec _ _)
  rw [he]
  exact Module.End.IsSemisimple_smul _ (h w hw)

theorem twist_commutes (hW : DegreeLaws x) (t : ℝ) (U : WeilDeligneRep₂ x.k x.P ℂ n)
    (u v : x.W) (h : U.ρ u * U.ρ v = U.ρ v * U.ρ u) :
    (twist x hW t U).ρ u * (twist x hW t U).ρ v =
      (twist x hW t U).ρ v * (twist x hW t U).ρ u := by
  rw [twist_action, twist_action, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, h, smul_comm]

theorem twist_character (hW : DegreeLaws x) (t : ℝ) (U : WeilDeligneRep₂ x.k x.P ℂ n) :
    ch (twist x hW t U).ρ = ch U.ρ * nrm x.k x.P t := by
  funext g
  by_cases hg : g ∈ x.W
  · simp only [ch, subgroupExtendByZero₃, Pi.mul_apply, dite_eq_left hg,
      twist_action, Matrix.trace_smul, smul_eq_mul, mul_comm]
  · simp [ch, subgroupExtendByZero₃, hg]

private theorem trace_top (A : Mat n ℂ) : trOn A ⊤ = A.trace := by
  have h : ∀ z, A.mulVecLin z ∈ (⊤ : Submodule ℂ (Fin n → ℂ)) := fun _ => trivial
  rw [trOn, dite_eq_left (fun z _ => h z), LinearMap.trace_restrict_eq_of_forall_mem ⊤ _ h]
  exact Matrix.trace_toLin'_eq A

private theorem trace_bot (A : Mat n ℂ) : trOn A ⊥ = 0 := by
  unfold trOn
  split
  · rename_i h
    have he : A.mulVecLin.restrict h = 0 := Subsingleton.elim _ _
    rw [he, map_zero]
  · rfl

private theorem dec_zero (hD : T.Dec) : dec x.k x.P 0 = 0 := by
  obtain ⟨m, hm⟩ := hD.isCh x 0
  simp only [Multiset.map_zero, Multiset.sum_zero] at hm
  apply hD.inj x
  dsimp only
  erw [hD.ex x m _ hm, Multiset.map_zero, Multiset.sum_zero]

/-- With zero monodromy only the zeroth primitive character survives. -/
theorem parameter_zero_N (hD : T.Dec) (U : WeilDeligneRep₂ x.k x.P ℂ n)
    (hn : 0 < n) (hN : U.N = 0) :
    U.par = (dec x.k x.P (ch U.ρ)).map fun c => ((c.1, 0), c.2) := by
  have htop : U.K 0 = ⊤ := by
    rw [WeilDeligneRep₂.K, hN, Matrix.mulVecLin_zero, LinearMap.ker_zero, pow_zero,
        Matrix.mulVecLin_one, LinearMap.range_id, inf_top_eq]
  have hbot (j : ℕ) (hj : j ≠ 0) : U.K j = ⊥ := by
    rw [WeilDeligneRep₂.K, hN, zero_pow hj, Matrix.mulVecLin_zero,
      LinearMap.range_zero, inf_bot_eq]
  have h0 : U.prim 0 = ch U.ρ := by
    simp only [WeilDeligneRep₂.prim, ch, htop, hbot _ (by decide : 0+1 ≠ 0),
      trace_top, trace_bot, sub_zero]
  have hpos (j : ℕ) (hj : j ≠ 0) : U.prim j = 0 := by
    funext g
    simp only [WeilDeligneRep₂.prim, hbot _ hj, hbot _ (Nat.succ_ne_zero j), sub_self,
      subgroupExtendByZero₃, Pi.zero_apply]
    split <;> rfl
  rw [WeilDeligneRep₂.par, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
  · simp [h0]
  · intro j _ hj
    rw [hpos j hj, dec_zero x hD, Multiset.map_zero]

/-- Uniqueness of character decomposition translates the exponents exactly. -/
theorem dec_shift (hW : DegreeLaws x) (hD : T.Dec) (t : ℝ)
    (U : WeilDeligneRep₂ x.k x.P ℂ n) :
    dec x.k x.P (ch (twist x hW t U).ρ) =
      (dec x.k x.P (ch U.ρ)).map fun a => (a.1, a.2 + t) := by
  apply hD.inj x
  dsimp only
  erw [hD.ex x n _ ⟨_, (twist x hW t U).smooth, rfl⟩, twist_character]
  conv_lhs =>
    lhs
    rw [← hD.ex x n _ ⟨_, U.smooth, rfl⟩]
  rw [← Multiset.sum_map_mul_right, Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro a _
  simp only [Function.comp_apply, nrm_add x hW, mul_assoc]

theorem parameter_shift (hW : DegreeLaws x) (hD : T.Dec) (t : ℝ)
    (U : WeilDeligneRep₂ x.k x.P ℂ n) (hn : 0 < n) (hN : U.N = 0) :
    (twist x hW t U).par = U.par.map fun a => (a.1, a.2 + t) := by
  rw [parameter_zero_N x hD (twist x hW t U) hn hN,
    parameter_zero_N x hD U hn hN, dec_shift x hW hD, Multiset.map_map, Multiset.map_map]
  rfl

theorem degreeLaws (h : T.Weil) (y : Pt) : DegreeLaws y where
  qpos := (h.phi y).2.2.1
  add u v := h.mul y _ u.property _ v.property
  inertial w hw := (h.ker y _ w.property).1.mpr hw

variable {k : Fld} [NumberField k] {π : CF k} {v : Place k}

theorem motivic_parameter (h : AutomorphicRepresentationsGL.T.ParOps) (π : CF k) (v : Place k) :
    (motivic π).f.par (ptV k v) =
      (π.f.par (ptV k v)).map fun a => (a.1,a.2 + (-1/2:ℝ)) := by
  have hh := (h π.rk (ptV k v) π.f).2.2.1 (-1/2:ℝ)
  rw [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat] at hh
  exact hh

private theorem cancel_shifts {α : Type*} (s : Multiset (α × ℝ)) :
    (s.map (fun a => (a.1, a.2 + (-1/2:ℝ)))).map (fun a => (a.1, a.2 + 1/2)) = s := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' s]
  apply Multiset.map_congr rfl
  intro a _
  simp only [Function.comp_apply, neg_div, add_assoc, neg_add_cancel, add_zero, Prod.mk.eta]

/-- This parameter-level implication is independent of the automorphic interface. -/
theorem untwist_parameter (hW : DegreeLaws x) (hD : T.Dec)
    (U : WeilDeligneRep₂ x.k x.P ℂ n) (hn : 0 < n) (hN : U.N = 0)
    (θ : Multiset ((BoundedIrreducibleWeilCharacter x.k x.P × ℕ) × ℝ))
    (hs : U.IsFrobeniusSemisimple)
    (hr : U.par = θ.map fun a => (a.1, a.2 + (-1/2:ℝ))) :
    (twist x hW (1/2) U).IsFrobeniusSemisimple ∧ (twist x hW (1/2) U).par = θ ∧
    (twist x hW (1/2) U).N = 0 ∧
    (∀ u w, U.ρ u * U.ρ w = U.ρ w * U.ρ u →
      (twist x hW (1/2) U).ρ u * (twist x hW (1/2) U).ρ w =
      (twist x hW (1/2) U).ρ w * (twist x hW (1/2) U).ρ u) ∧
    ∀ g : x.W, g.val ∈ LocalInertiaGroup x.k x.P → (twist x hW (1/2) U).ρ g = U.ρ g := by
  refine ⟨twist_semisimple _ _ _ _ hs, ?_, hN, twist_commutes _ _ _ _, ?_⟩
  · rw [parameter_shift _ hW hD _ U hn hN, hr]
    exact cancel_shifts _
  · intro g hg
    rw [twist_action, inertia_norm _ hW _ g hg, one_smul]

/-- Undo the motivic normalization. Every inertia matrix remains unchanged. -/
theorem untwist_of_laws (hW : DegreeLaws (ptV k v)) (hD : T.Dec)
    (hA : AutomorphicRepresentationsGL.T.ParOps)
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ n)
    (hr : IsRec (motivic π) v U) (hn : 0 < n) (hN : U.N = 0) :
    ∃ V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ n,
      IsRec π v V ∧ V.N = 0 ∧
      (∀ u w, U.ρ u * U.ρ w = U.ρ w * U.ρ u → V.ρ u * V.ρ w = V.ρ w * V.ρ u) ∧
      ∀ g : (ptV k v).W, g.val ∈ LocalInertiaGroup (ptV k v).k (ptV k v).P → V.ρ g = U.ρ g := by
  obtain ⟨hs, hp, h⟩ := untwist_parameter (ptV k v) hW hD U hn hN (π.f.par (ptV k v)) hr.1
    (hr.2.trans (motivic_parameter hA π v))
  exact ⟨twist (ptV k v) hW (1/2) U, ⟨hs, hp⟩, h⟩

theorem untwist (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ n)
    (hr : IsRec (motivic π) v U) (hn : 0 < n) (hN : U.N = 0) :
    ∃ V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ n,
      IsRec π v V ∧ V.N = 0 ∧
      (∀ u w, U.ρ u * U.ρ w = U.ρ w * U.ρ u → V.ρ u * V.ρ w = V.ρ w * V.ρ u) ∧
      ∀ g : (ptV k v).W, g.val ∈ LocalInertiaGroup (ptV k v).k (ptV k v).P → V.ρ g = U.ρ g :=
  untwist_of_laws (degreeLaws Results.words.1.2.2.1.2.1 _) Results.words.1.2.2.2.1.constituents
    Results.words.1.2.2.2.2.1.parameters U hr hn hN

/-- Input for the conductor criterion using only abelian inertia. -/
theorem motivic_to_unitary (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2)
    (hr : IsRec (motivic π) v U) (hn : U.N = 0)
    (hc : ∀ u w : (ptV k v).W, u.val ∈ LocalInertiaGroup (ptV k v).k (ptV k v).P →
      w.val ∈ LocalInertiaGroup (ptV k v).k (ptV k v).P → U.ρ u * U.ρ w = U.ρ w * U.ρ u)
    (hd : ∀ g : (ptV k v).W, g.val ∈ LocalInertiaGroup (ptV k v).k (ptV k v).P →
      (U.ρ g).det = 1) :
    ∃ V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2,
      IsRec π v V ∧ V.N = 0 ∧
      (∀ u w : (ptV k v).W, u.val ∈ LocalInertiaGroup (ptV k v).k (ptV k v).P →
        w.val ∈ LocalInertiaGroup (ptV k v).k (ptV k v).P → V.ρ u * V.ρ w = V.ρ w * V.ρ u) ∧
      ∀ g : (ptV k v).W, g.val ∈ LocalInertiaGroup (ptV k v).k (ptV k v).P → (V.ρ g).det = 1 := by
  obtain ⟨V, hv, hV, he, hi⟩ := untwist U hr (by decide) hn
  exact ⟨V, hv, hV, fun u w hu hw => he u w (hc u w hu hw), fun g hg => by rw [hi g hg, hd g hg]⟩

/-- The same operation respects commutativity on the whole Weil group. -/
theorem motivic_to_unitary_all (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2)
    (hr : IsRec (motivic π) v U) (hn : U.N = 0)
    (hc : ∀ u w, U.ρ u * U.ρ w = U.ρ w * U.ρ u)
    (hd : ∀ g : (ptV k v).W, g.val ∈ LocalInertiaGroup (ptV k v).k (ptV k v).P →
      (U.ρ g).det = 1) :
    ∃ V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2,
      IsRec π v V ∧ V.N = 0 ∧ (∀ u w, V.ρ u * V.ρ w = V.ρ w * V.ρ u) ∧
      ∀ g : (ptV k v).W, g.val ∈ LocalInertiaGroup (ptV k v).k (ptV k v).P → (V.ρ g).det = 1 := by
  obtain ⟨V, hv, hV, he, hi⟩ := untwist U hr (by decide) hn
  exact ⟨V, hv, hV, fun u w => he u w (hc u w), fun g hg => by rw [hi g hg, hd g hg]⟩

end NumberFieldES.Untwist

#print axioms NumberFieldES.Untwist.parameter_shift
#print axioms IsRec
#print axioms NumberFieldES.Untwist.untwist_parameter
#print axioms NumberFieldES.Untwist.untwist_of_laws
#print axioms NumberFieldES.Untwist.motivic_to_unitary
#print axioms NumberFieldES.Untwist.motivic_to_unitary_all
