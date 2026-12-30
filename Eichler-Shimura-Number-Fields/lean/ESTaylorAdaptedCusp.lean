import ESTaylorLocalCosets

/-!
# Returning all local branches to an adapted finite adelic cusp

The auxiliary denominator is chosen from the finitely many nonintegral
components. At level primes the correction reduces to one in the full
matrix quotient. Away from the level the diagonal cusp representative
rescales only the upper-right entry.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology Matrix
open CharactersWithLocalConditions (Fld)
open MainClauses.AbelianCuspForms (Place)
open scoped Classical
namespace NumberFieldES.Taylor

variable {k : Fld} [NumberField k] {N : Ideal (𝓞 k)} {p : Good N} {w : 𝓞 k}

abbrev LocalGL (v : Place k) := GLtwo (Vk v)
abbrev IntegralGL (v : Place k) := GLtwo (Ov v)
abbrev embedGL (v : Place k) : IntegralGL v →* LocalGL v := GeneralLinearGroup.map (jv v)
abbrev finiteGL (k : Fld) [NumberField k] := ∀ v : Place k, LocalGL v

def IsDiagonal (v : Place k) (g : LocalGL v) : Prop :=
  ∃ a b : (Vk v)ˣ, g.val = !![a.val,0;0,b.val]

structure AdaptedCusp (p : Good N) (x : finiteGL k) : Prop where
  atPrime : x p.val = 1
  atLevel : ∀ v : Place k, v.asIdeal ∣ N → x v ∈ (embedGL v).range
  diagonal : ∀ v : Place k, ¬ v.asIdeal ∣ N → IsDiagonal v (x v)
  adelic : ∀ᶠ v in cofinite, x v ∈ (embedGL v).range

theorem away_denominator (v : Place k) (hv : v ≠ p.val) (a : Vk v) :
    ∃ e : 𝓞 k, e ∉ p.val.asIdeal ∧ kv v e.val * a ∈ v.adicCompletionIntegers k := by
  have hnot : ¬ v.asIdeal ≤ p.val.asIdeal :=
    fun h => hv (HeightOneSpectrum.ext (v.isMaximal.eq_of_le p.val.isPrime.ne_top h))
  obtain ⟨b,hb,hbp⟩ := Set.not_subset.mp hnot
  have ht : Valued.v (kv v b.val) < 1 := by
    rw [show Valued.v (kv v b.val) = v.valuation k b.val from v.valuedAdicCompletion_eq_valuation' b.val]
    exact (v.valuation_lt_one_iff_mem (K := k) b).mpr hb
  have hn : Tendsto (fun n : ℕ => (kv v b.val)^n * a) atTop (𝓝 0) := by
    simpa using (Valued.tendsto_zero_pow_of_v_lt_one ht).mul_const a
  have ho : IsOpen (v.adicCompletionIntegers k : Set (Vk v)) := Valued.isOpen_valuationSubring _
  obtain ⟨n,hn⟩ := (hn.eventually (ho.eventually_mem (zero_mem _))).exists
  refine ⟨b ^ n, fun h => hbp (p.val.isPrime.mem_of_pow_mem n h), ?_⟩
  rw [show (b ^ n : 𝓞 k).val = b.val ^ n from rfl,map_pow]
  exact hn

theorem AdaptedCusp.denominator {x : finiteGL k} (hx : AdaptedCusp p x) :
    ∃ e : 𝓞 k, e ∉ p.val.asIdeal ∧ ∀ v : Place k, x v ∉ (embedGL v).range →
      ∀ z : 𝓞 k, e ∣ z → kv v z.val * (x v 1 1 / x v 0 0) ∈ v.adicCompletionIntegers k := by
  let T := (eventually_cofinite.mp hx.adelic).toFinset
  have aux (v : Place k) : ∃ a : 𝓞 k, a ∉ p.val.asIdeal ∧ (x v ∉ (embedGL v).range →
      kv v a.val * (x v 1 1 / x v 0 0) ∈ v.adicCompletionIntegers k) := by
    by_cases hv : v = p.val
    · subst v
      exact ⟨1, p.val.isPrime.one_notMem, fun h => (h (hx.atPrime.symm ▸ one_mem _)).elim⟩
    obtain ⟨a,ha,hv⟩ := away_denominator v hv (x v 1 1 / x v 0 0)
    exact ⟨a,ha,fun _ => hv⟩
  choose a ha hax using aux
  refine ⟨∏ v ∈ T, a v,?_,?_⟩
  · intro h
    obtain ⟨v,_,hv⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact ha v hv
  · intro v hv z hz
    have hT : v ∈ T := Set.Finite.mem_toFinset _ |>.mpr hv
    obtain ⟨r,hr⟩ := dvd_trans (Finset.dvd_prod_of_mem a hT) hz
    rw [hr, show (a v * r : 𝓞 k).val = (a v).val * r.val from rfl, map_mul,
      mul_comm _ (kv v r.val), mul_assoc]
    exact mul_mem (iv v r).property (hax v hv)

abbrev reduceGL (N : Ideal (𝓞 k)) (v : Place k) :
    IntegralGL v →* GLtwo (Ov v ⧸ N.map (iv v)) :=
  GeneralLinearGroup.map (Ideal.Quotient.mk _)

abbrev rationalAt (M : Mat (𝓞 k)) (v : Place k) : Mat (Vk v) :=
  (M.map (iv v)).map (jv v)

def FixesAt (N : Ideal (𝓞 k)) (v : Place k) (g : LocalGL v) (M : Mat (𝓞 k)) : Prop :=
  ∃ B : IntegralGL v, rationalAt M v * g.val = g.val * (embedGL v B).val ∧
    (v.asIdeal ∣ N → reduceGL N v B = 1)

theorem level_of_congruence (v : Place k) (M : Mat (𝓞 k))
    (h : M.map (Ideal.Quotient.mk N) = 1) (A : IntegralGL v) (ha : A.val = M.map (iv v)) :
    reduceGL N v A = 1 := by
  let q := Ideal.Quotient.mk (N.map (iv v))
  let φ := Ideal.Quotient.lift N (q.comp (iv v)) (by
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
  apply Units.ext
  change A.val.map q = 1
  rw [ha]
  change φ.mapMatrix (M.map (Ideal.Quotient.mk N)) = 1
  rw [h,map_one]

theorem fixes_integral (hw : RayGenerator p w)
    (v : Place k) (hv : v ≠ p.val) (g : LocalGL v) (hg : g ∈ (embedGL v).range)
    (M : Mat (𝓞 k)) (hM : M.det = w) (hN : M.map (Ideal.Quotient.mk N) = 1) :
    FixesAt N v g M := by
  obtain ⟨X,rfl⟩ := hg
  let A : IntegralGL v := GeneralLinearGroup.mk'' (M.map (iv v))
    (by
      change IsUnit ((iv v).mapMatrix M).det
      rw [← RingHom.map_det,hM]
      exact hw.iv_unit v hv)
  refine ⟨X⁻¹ * A * X,?_,fun _ => ?_⟩
  · have h : embedGL v A * embedGL v X =
        embedGL v X * embedGL v (X⁻¹ * A * X) := by
      rw [← map_mul,← map_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
    exact congrArg Units.val h
  · rw [map_mul,map_mul,map_inv,level_of_congruence v M hN A rfl,mul_one,inv_mul_cancel]

theorem fixes_diagonal (hw : RayGenerator p w)
    (v : Place k) (hv : v ≠ p.val) (g : LocalGL v) (hg : IsDiagonal v g)
    (hN : ¬ v.asIdeal ∣ N) (M : Mat (𝓞 k)) (hM : M.det = w) (hT : M 1 0 = 0)
    (hz : kv v (M 0 1).val * (g 1 1 / g 0 0) ∈ v.adicCompletionIntegers k) :
    FixesAt N v g M := by
  let z : Ov v := ⟨_,hz⟩
  have hd : M 0 0 * M 1 1 = w := by simpa [det_fin_two,hT] using hM
  let B : IntegralGL v := GeneralLinearGroup.mk'' !![iv v (M 0 0),z;0,iv v (M 1 1)]
    (by simpa [det_fin_two,←map_mul,hd] using hw.iv_unit v hv)
  refine ⟨B,?_,fun h => (hN h).elim⟩
  obtain ⟨a,b,he⟩ := hg
  have hz' : jv v z = kv v (M 0 1).val * (b.val / a.val) := by
    change kv v (M 0 1).val * (g.val 1 1 / g.val 0 0) = _
    rw [he]
    rfl
  rw [he]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [B,rationalAt,embedGL,mul_apply,Fin.sum_univ_two,hT]
  all_goals first
    | exact (kv v).map_zero
    | exact HeightOneSpectrum.adicCompletion.coe_zero k v
    | exact (jv v).map_zero
    | exact mul_comm _ _
    | change kv v (M 0 1).val * b.val = a.val * jv v z
      rw [hz',mul_left_comm,mul_div_cancel₀ _ a.ne_zero]

theorem AdaptedCusp.corrections {x : finiteGL k} (hx : AdaptedCusp p x)
    (hw : RayGenerator p w) :
    ∃ e : 𝓞 k, e ∉ p.val.asIdeal ∧
      ∀ M, Chart p w e M → ∀ v : Place k, v ≠ p.val → ∀ i, FixesAt N v (x v) (M i) := by
  obtain ⟨e,he,hd⟩ := hx.denominator
  refine ⟨e,he,?_⟩
  intro M hm v hv i
  by_cases h : x v ∈ (embedGL v).range
  · exact fixes_integral hw v hv _ h _ (hm.det i) (hm.level i)
  · have hN : ¬ v.asIdeal ∣ N := fun hn => h (hx.atLevel v hn)
    exact fixes_diagonal hw v hv _ (hx.diagonal v hN) hN _ (hm.det i)
      (hm.triangular i) (hd v h _ (hm.auxiliary i))


def Realizes (p : Good N) (w e : 𝓞 k) (x : finiteGL k) (M : Option (Residue p) → Mat (𝓞 k)) :
    Prop := Chart p w e M ∧ LocalBranches p w M ∧
      (∀ v : Place k, v ≠ p.val → ∀ i, FixesAt N v (x v) (M i))

theorem RayGenerator.realized (hw : RayGenerator p w) {x : finiteGL k} (hx : AdaptedCusp p x) :
    ∃ (e : 𝓞 k) (l : Residue p → 𝓞 k), e ∉ p.val.asIdeal ∧ Realizes p w e x (branch w l) := by
  obtain ⟨e,he,hcorr⟩ := hx.corrections hw
  obtain ⟨l,hl,hn,hd⟩ := hw.lifts e he
  have hc : Chart p w e (branch w l) := by
    refine ⟨det_branch _ _,?_,hw.level_branch _ hn,?_,hw.right_cosets _ hl⟩
    · intro i; cases i <;> rfl
    · rintro (_|t)
      · exact dvd_zero _
      · exact hd t
  exact ⟨e,l,he,hc,hw.local_branches l hl,hcorr _ hc⟩

theorem standard_cusp (p : Good N) : AdaptedCusp p (1 : finiteGL k) := by
  refine ⟨rfl,fun _ _ => one_mem _,?_,Eventually.of_forall (fun _ => one_mem _)⟩
  intro v _
  refine ⟨1,1,?_⟩
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;> simp

end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.AdaptedCusp.denominator
#print axioms NumberFieldES.Taylor.AdaptedCusp.corrections
#print axioms NumberFieldES.Taylor.RayGenerator.realized
#print axioms NumberFieldES.Taylor.standard_cusp