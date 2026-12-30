import ESTaylorHeckeSystem

/-!
# The orbit of U₁ on the right cosets and its Hecke sum

The ambient product need not impose a support condition. Every element
of the double coset, including every chosen representative of an orbit
point, is integral away from the prime.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Matrix Filter
open CharactersWithLocalConditions (Fld)
open MainClauses.AbelianCuspForms (Place)
open scoped Classical
namespace NumberFieldES.Taylor

variable {k : Fld} [NumberField k] {N : Ideal (𝓞 k)} {p : Good N} {w : 𝓞 k}

def RayGenerator.levelOrbit (hw : RayGenerator p w) : Set (finiteGL k ⧸ U₁ N) :=
  MulAction.orbit (U₁ N) (QuotientGroup.mk hw.diag)

theorem RayGenerator.mem_levelOrbit (hw : RayGenerator p w) (g : finiteGL k) :
    QuotientGroup.mk g ∈ hw.levelOrbit ↔ InDouble N hw.diag g := by
  rw [levelOrbit,MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨a,h⟩
    change (QuotientGroup.mk (a.val * hw.diag) : finiteGL k ⧸ U₁ N) = QuotientGroup.mk g at h
    exact ⟨a.val,a.property,_,QuotientGroup.eq.mp h,(mul_inv_cancel_left _ _).symm⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    refine ⟨⟨a,ha⟩,?_⟩
    change (QuotientGroup.mk (a * hw.diag) : finiteGL k ⧸ U₁ N) =
      QuotientGroup.mk (a * hw.diag * b)
    exact QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact hb)

theorem level_integral (v : Place k) {g : LocalGL v} (hg : g ∈ levelAt N v) :
    g ∈ (embedGL v).range := by
  rw [levelAt] at hg
  split at hg
  · obtain ⟨a,_,ha⟩ := hg
    exact ⟨a,ha⟩
  · exact hg

theorem RayGenerator.integral_away (hw : RayGenerator p w)
    {q : finiteGL k ⧸ U₁ N} (hq : q ∈ hw.levelOrbit)
    {v : Place k} (hv : v ≠ p.val) : q.out v ∈ (embedGL v).range := by
  have h : InDouble N hw.diag q.out :=
    (hw.mem_levelOrbit _).mp (by rw [show (QuotientGroup.mk q.out : finiteGL k ⧸ U₁ N) = q from q.out_eq]; exact hq)
  obtain ⟨a,ha,b,hb,he⟩ := h
  rw [he,Pi.mul_apply,Pi.mul_apply,diag,packet,Pi.mulSingle_eq_of_ne hv,mul_one]
  exact mul_mem (level_integral v (ha v)) (level_integral v (hb v))

theorem RayGenerator.level_bijection (hw : RayGenerator p w)
    (l : Residue p → 𝓞 k) (hl : ∀ t, Ideal.Quotient.mk p.val.asIdeal (l t) = t) :
    Set.BijOn (fun i => QuotientGroup.mk (hw.packet (branch w l i) (det_branch w l i)))
      Set.univ hw.levelOrbit := by
  let D := fun i => hw.packet (branch w l i) (det_branch w l i)
  have hin (i) : Double !![iv p.val w,0;0,1] ((branch w l i).map (iv p.val)) := by
    have heq : (branch w l i).map (iv p.val) =
        branch (iv p.val w) (fun t => iv p.val (l t)) i := by
      apply Matrix.ext
      intro a b
      cases i <;> fin_cases a <;> fin_cases b <;> simp [branch]
    rw [heq]
    exact branch_double _ _ _
  have hd (i) : InDouble N hw.diag (D i) := hw.packet_in_double _ _ (hin i)
  have he (g) := hw.full_packet (det_branch w l) (hw.local_branches l hl) hin g
  refine ⟨fun i _ => (hw.mem_levelOrbit _).mpr (hd i),?_,?_⟩
  · intro i _ j _ hij
    apply ((he (D j)).mp (hd j)).unique
    · exact ⟨_, QuotientGroup.eq.mp hij, (mul_inv_cancel_left _ _).symm⟩
    · exact ⟨1,one_mem _,(mul_one _).symm⟩
  · intro q hq
    have h : InDouble N hw.diag q.out :=
      (hw.mem_levelOrbit _).mp (by rw [show (QuotientGroup.mk q.out : finiteGL k ⧸ U₁ N) = q from q.out_eq]; exact hq)
    obtain ⟨i,⟨u,hu,hu'⟩,_⟩ := (he _).mp h
    refine ⟨i,Set.mem_univ _,?_⟩
    have hh : (QuotientGroup.mk (D i) : finiteGL k ⧸ U₁ N) = QuotientGroup.mk q.out :=
      QuotientGroup.eq.mpr (by rw [hu',inv_mul_cancel_left]; exact hu)
    exact hh.trans q.out_eq

theorem RayGenerator.level_degree (hw : RayGenerator p w) :
    hw.levelOrbit.Finite ∧ hw.levelOrbit.ncard = 1 + Ideal.absNorm p.val.asIdeal := by
  obtain ⟨l,hl,_,_⟩ := hw.lifts 1 p.val.isPrime.one_notMem
  have hb := hw.level_bijection l hl
  refine ⟨hb.finite_iff_finite.mp (Set.finite_univ),?_⟩
  let _ : Fintype (Residue p) := Fintype.ofFinite _
  have hc : Fintype.card (Residue p) = Ideal.absNorm p.val.asIdeal :=
    Nat.card_eq_fintype_card.symm
  rw [← hb.ncard_eq,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_option,hc,add_comm]

theorem RayGenerator.level_sum (hw : RayGenerator p w)
    (l : Residue p → 𝓞 k) (hl : ∀ t, Ideal.Quotient.mk p.val.asIdeal (l t) = t)
    {W : Type*} [AddCommMonoid W] (f : finiteGL k → W)
    (hf : ∀ g, ∀ u ∈ U₁ N, f (g * u) = f g) :
    let _ : Fintype (Residue p) := Fintype.ofFinite _
    ∑ᶠ q ∈ hw.levelOrbit, f q.out =
      ∑ i, f (hw.packet (branch w l i) (det_branch w l i)) := by
  let _ : Fintype (Residue p) := Fintype.ofFinite _
  dsimp only
  have hb := hw.level_bijection l hl
  rw [← hb.image_eq,Set.image_univ,finsum_mem_range (Set.injOn_univ.mp hb.injOn),
    finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨u,hu⟩ := QuotientGroup.mk_out_eq_mul (U₁ N)
    (hw.packet (branch w l i) (det_branch w l i))
  rw [hu,hf _ _ u.property]

end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.RayGenerator.integral_away
#print axioms NumberFieldES.Taylor.RayGenerator.level_degree
#print axioms NumberFieldES.Taylor.RayGenerator.level_sum