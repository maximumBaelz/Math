import OrbitRanks
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Independent representatives and the Galois averaging argument

A vector-space version of Rado's theorem is proved here by induction, keeping
a subspace B of already occupied directions in place of a quotient.
-/
noncomputable section
open Module Submodule
open scoped Classical
namespace OrbitRanks

section Rado
variable {F V I : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable [DecidableEq I]

/-- Span of all admissible representatives of the labels in J. -/
def pool (F : Type*) [Field F] [Module F V] (S : I → Set V) (J : Finset I) : Submodule F V :=
  Submodule.span F {v | ∃ i ∈ J, v ∈ S i}

def chosen (v : I → V) (i : I) : Set V := {v i}

omit [FiniteDimensional F V] [DecidableEq I] in
lemma pool_le {S : I → Set V} {J : Finset I} {B : Submodule F V} :
    pool F S J ≤ B ↔ ∀ i ∈ J, ∀ v ∈ S i, v ∈ B := by
  rw [pool, Submodule.span_le]
  constructor
  · intro h i hi v hv
    exact h ⟨i, hi, hv⟩
  · rintro h v ⟨i, hi, hv⟩
    exact h i hi v hv

omit [FiniteDimensional F V] [DecidableEq I] in
lemma in_pool {S : I → Set V} {J : Finset I} {i : I} (hi : i ∈ J)
    {v : V} (hv : v ∈ S i) : v ∈ pool F S J :=
  Submodule.subset_span ⟨i, hi, hv⟩

omit [FiniteDimensional F V] in
lemma pool_union (S : I → Set V) (J T : Finset I) :
    pool F S (J ∪ T) = pool F S J ⊔ pool F S T := by
  apply le_antisymm
  · refine pool_le.mpr ?_
    intro i hi v hv
    rcases Finset.mem_union.mp hi with h|h
    · exact Submodule.mem_sup_left (in_pool h hv)
    · exact Submodule.mem_sup_right (in_pool h hv)
  · refine sup_le (pool_le.mpr ?_) (pool_le.mpr ?_)
    · exact fun _ hi _ hv => in_pool (Finset.mem_union_left _ hi) hv
    · exact fun _ hi _ hv => in_pool (Finset.mem_union_right _ hi) hv

def Fits (S : I → Set V) (B : Submodule F V) (J : Finset I) : Prop :=
  ∀ T ⊆ J, finrank F B + T.card ≤ finrank F ↥(B ⊔ pool F S T)

def Picks (S : I → Set V) (B : Submodule F V) (J : Finset I) (v : I → V) : Prop :=
  (∀ i ∈ J, v i ∈ S i) ∧ finrank F B + J.card ≤ finrank F ↥(B ⊔ pool F (chosen v) J)

lemma glue {S : I → Set V} {B : Submodule F V} {J T : Finset I} {u v : I → V}
    (ht : T ⊆ J) (hu : Picks S B T u)
    (hv : Picks S (B ⊔ pool F (chosen u) T) (J \ T) v) :
    ∃ w, Picks S B J w := by
  let w := fun i => if i ∈ T then u i else v i
  refine ⟨w, ?_, ?_⟩
  · intro i hi
    by_cases h : i ∈ T
    · simpa [w, h] using hu.1 i h
    · simpa [w, h] using hv.1 i (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  · have le : (B ⊔ pool F (chosen u) T) ⊔ pool F (chosen v) (J \ T) ≤
        B ⊔ pool F (chosen w) J := by
      rw [sup_assoc]
      apply sup_le_sup_left
      refine sup_le (pool_le.mpr ?_) (pool_le.mpr ?_)
      · intro i hi x hx
        exact in_pool (ht hi) (by simpa [chosen, w, hi] using hx)
      · intro i hi x hx
        obtain ⟨hij,hit⟩ := Finset.mem_sdiff.mp hi
        exact in_pool hij (by simpa [chosen, w, hit] using hx)
    apply le_trans _ (Submodule.finrank_mono le)
    have c := Finset.card_sdiff_add_card_eq_card ht
    have a := hu.2
    have b := hv.2
    omega

/-- The induction uses dimension modulo B. A tight subset can be treated
first. Without one, a single new vector costs at most one dimension. -/
theorem choose_reps (S : I → Set V) (J : Finset I) (B : Submodule F V)
    (h : Fits S B J) : ∃ v, Picks S B J v := by
  induction J using Finset.strongInductionOn generalizing B with
  | _ J ih =>
    by_cases he : J = ∅
    · subst J
      refine ⟨fun _ => 0, by simp, ?_⟩
      simpa using (Submodule.finrank_mono
        (show B ≤ B ⊔ pool F (chosen (fun _ : I => (0 : V))) ∅ from le_sup_left))
    by_cases tight : ∃ T : Finset I, T ⊂ J ∧ T.Nonempty ∧
        finrank F ↥(B ⊔ pool F S T) = finrank F B + T.card
    · obtain ⟨T, ht, hn, heq⟩ := tight
      have ts := (Finset.ssubset_def.mp ht).1
      obtain ⟨u, hu⟩ := ih T ht B (fun Y hy => h Y (Finset.Subset.trans hy ts))
      have sub : pool F (chosen u) T ≤ pool F S T := by
        refine pool_le.mpr ?_
        intro i hi x hx
        obtain rfl : x = u i := hx
        exact in_pool hi (hu.1 i hi)
      have same : B ⊔ pool F (chosen u) T = B ⊔ pool F S T :=
        Submodule.eq_of_le_of_finrank_le (sup_le_sup_left sub _) (heq.le.trans hu.2)
      have rem : Fits S (B ⊔ pool F (chosen u) T) (J \ T) := by
        rw [same]
        intro Y hy
        have hd : Disjoint T Y := Finset.disjoint_sdiff.mono_right hy
        have hw := h (T ∪ Y) (Finset.union_subset ts (Finset.Subset.trans hy Finset.sdiff_subset))
        rw [Finset.card_union_of_disjoint hd, pool_union, ← sup_assoc, ← add_assoc] at hw
        rw [heq]
        exact hw
      obtain ⟨v,hv⟩ := ih _ (Finset.sdiff_ssubset ts hn) _ rem
      exact glue ts hu hv
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have ts : {i} ⊆ J := Finset.singleton_subset_iff.mpr hi
      have ex : ∃ v ∈ S i, v ∉ B := by
        by_contra! hn
        have hs : pool F S {i} ≤ B := pool_le.mpr (by simpa using hn)
        have ht := h {i} ts
        rw [sup_eq_left.mpr hs, Finset.card_singleton] at ht
        omega
      obtain ⟨v,hv,hb⟩ := ex
      let u : I → V := fun _ => v
      have one : pool F (chosen u) {i} = Submodule.span F {v} := by
        unfold pool
        congr 1
        ext x
        simp [chosen, u]
      have inc : finrank F ↥(B ⊔ pool F (chosen u) {i}) = finrank F B + 1 := by
        rw [one, Submodule.finrank_sup_span_singleton hb]
      have hu : Picks S B {i} u := by
        refine ⟨by simpa [u] using hv, ?_⟩
        rw [inc, Finset.card_singleton]
      have rem : Fits S (B ⊔ pool F (chosen u) {i}) (J \ {i}) := by
        intro Y hy
        by_cases ye : Y = ∅
        · rw [ye, Finset.card_empty, add_zero]
          exact Submodule.finrank_mono le_sup_left
        have ys : Y ⊆ J := Finset.Subset.trans hy Finset.sdiff_subset
        have lt : Y ⊂ J := (Finset.ssubset_iff_of_subset ys).mpr
          ⟨i, hi, fun hiy => (Finset.mem_sdiff.mp (hy hiy)).2 (by simp)⟩
        have ne : finrank F ↥(B ⊔ pool F S Y) ≠ finrank F B + Y.card :=
          fun e => tight ⟨Y, lt, Finset.nonempty_iff_ne_empty.mpr ye, e⟩
        apply le_trans _ (Submodule.finrank_mono (sup_le_sup_right
          (show B ≤ B ⊔ pool F (chosen u) {i} from le_sup_left) (pool F S Y)))
        have hh := h Y ys
        omega
      obtain ⟨w, hw⟩ := ih _ (Finset.sdiff_ssubset ts (Finset.singleton_nonempty i)) _ rem
      exact glue ts hu hw

/-- Rado's theorem for finitely many sets of vectors. -/
theorem rado [Fintype I] (S : I → Set V)
    (h : ∀ T : Finset I, T.card ≤ finrank F (pool F S T)) :
    ∃ v : I → V, (∀ i, v i ∈ S i) ∧ LinearIndependent F v := by
  have hf : Fits S (⊥ : Submodule F V) Finset.univ := by
    intro T _
    rw [sup_eq_right.mpr bot_le, finrank_bot, zero_add]
    exact h T
  obtain ⟨v, hv, hr⟩ := choose_reps S Finset.univ ⊥ hf
  refine ⟨v, fun i => hv i (Finset.mem_univ _), ?_⟩
  have eq : pool F (chosen v) Finset.univ = Submodule.span F (Set.range v) := by
    unfold pool
    congr 1
    ext x
    simp [chosen, Set.mem_range, eq_comm]
  rw [eq, sup_eq_right.mpr bot_le, finrank_bot, zero_add, Finset.card_univ] at hr
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  exact le_antisymm hr (finrank_range_le_card v)

end Rado

section Symmetry

open Matrix
variable {r d k : ℕ} {F : Type*} [Field F]

/-- The finite permutation group induced on the labels of an evaluation matrix.
Repeated rows cause no problem. -/
def symmetries (W : Matrix (Fin r) (Fin k) F) : Subgroup (Equiv.Perm (Fin r)) where
  carrier := {π | ∃ g : F ≃+* F, ∀ a, g ∘ W a = W (π a)}
  one_mem' := ⟨RingEquiv.refl F, fun _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨g.trans f, ?_⟩
    intro i
    change f ∘ (g ∘ W i) = W (a (b i))
    rw [hg, hf]
  inv_mem' := by
    rintro a ⟨f, hf⟩
    refine ⟨f.symm, ?_⟩
    intro i
    have h := hf (a.symm i)
    rw [Equiv.apply_symm_apply] at h
    change f.symm ∘ W i = W (a.symm i)
    rw [← h]
    funext j
    exact f.symm_apply_apply _

def TransitiveRows (W : Matrix (Fin r) (Fin k) F) : Prop :=
  ∀ a b, ∃ π : symmetries W, π.val a = b

private lemma average_count {W : Matrix (Fin r) (Fin k) F} (h : TransitiveRows W)
    (J : Finset (Fin r)) (a : Fin r) :
    r * (∑ g : symmetries W, if g.val a ∈ J then 1 else 0 : ℕ) =
      Fintype.card (symmetries W) * J.card := by
  let f (x : Fin r) (g : symmetries W) : ℕ := if g.val x ∈ J then 1 else 0
  have same (b : Fin r) : (∑ g, f a g) = ∑ g, f b g := by
    obtain ⟨p, hp⟩ := h b a
    refine Fintype.sum_equiv (Equiv.mulRight p) _ _ ?_
    intro g
    change f a g = f b (g * p)
    simp only [f, Subgroup.coe_mul, Equiv.Perm.mul_apply, hp]
  have row (g : symmetries W) : (∑ x, f x g) = J.card := by
    calc
      _ = ∑ y : Fin r, if y ∈ J then 1 else (0 : ℕ) :=
        Fintype.sum_equiv g.val _ _ (fun _ => rfl)
      _ = _ := by simp
  calc
    _ = ∑ _b : Fin r, ∑ g, f a g := by simp [f]
    _ = ∑ b : Fin r, ∑ g, f b g := Finset.sum_congr rfl (fun b _ => same b)
    _ = _ := by rw [Finset.sum_comm]; simp [row]

/-- Independent conjugate columns can be chosen for every target row.
The source e may repeat labels and may omit some labels. The set of row labels is a single orbit. -/
theorem transversal {W : Matrix (Fin r) (Fin k) F} (hw : TransitiveRows W)
    (B : Matrix (Fin d) (Fin d) F) (hb : B.det ≠ 0) (e : Fin d → Fin r)
    (hr : 0 < r) (hd : r ≤ d) :
    ∃ (p : Fin r → Fin d) (g : Fin r → F ≃+* F),
      (∀ a, g a ∘ W (e (p a)) = W a) ∧
      LinearIndependent F (fun a i => g a (B i (p a))) := by
  let G := symmetries W
  let S := fun a : Fin r => {v : Fin d → F | ∃ (i : Fin d) (f : F ≃+* F),
    f ∘ W (e i) = W a ∧ v = fun j => f (B j i)}
  have bound (J : Finset (Fin r)) (g : G) :
      (∑ i, if g.val (e i) ∈ J then 1 else 0 : ℕ) ≤ finrank F (pool F S J) := by
    obtain ⟨f,hf⟩ := g.property
    let D := Finset.univ.filter fun i => g.val (e i) ∈ J
    let V := pool F S J
    let w : D → V := fun i => ⟨fun j => f (B j i.val), in_pool
      (Finset.mem_filter.mp i.property).2 ⟨i.val,f,hf _,rfl⟩⟩
    have det : (f.mapMatrix B).det ≠ 0 := by
      rw [← RingEquiv.map_det]
      exact (map_ne_zero f).mpr hb
    have hi : LinearIndependent F w := by
      apply LinearIndependent.of_comp V.subtype
      exact (Matrix.linearIndependent_cols_of_det_ne_zero det).comp
        (fun i : D => i.val) Subtype.val_injective
    have n := hi.fintype_card_le_finrank
    rw [Fintype.card_coe, show D.card = _ from Finset.card_filter _ _] at n
    exact n
  have hall (J : Finset (Fin r)) : J.card ≤ finrank F (pool F S J) := by
    let count (i : Fin d) (g : G) := if g.val (e i) ∈ J then 1 else (0 : ℕ)
    have sum : (∑ g : G, ∑ i, count i g) ≤ Fintype.card G * finrank F (pool F S J) := by
      simpa [count] using Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun g _ => bound J g)
    have exactCount : r * (∑ g : G, ∑ i, count i g) =
        d * (Fintype.card G * J.card) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      have hh (i : Fin d) : r * (∑ g : G, count i g) = Fintype.card G * J.card :=
        average_count hw J (e i)
      simp_rw [hh]
      simp
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := G))
    apply Nat.le_of_mul_le_mul_left _ hr
    exact (Nat.mul_le_mul_right _ hd).trans
      (exactCount.ge.trans (Nat.mul_le_mul_left _ sum))
  obtain ⟨v,hv,hlin⟩ := rado S hall
  choose p g hg hv' using hv
  refine ⟨p, g, hg, ?_⟩
  exact (show v = fun a i => g a (B i (p a)) from funext hv') ▸ hlin

/-- A transitive family of distinct roots gives transitive evaluation rows. -/
theorem transitive_of_roots {W : Matrix (Fin r) (Fin k) F} (z : Fin r → F)
    (hinj : Function.Injective z)
    (stable : ∀ (g : F ≃+* F) i, ∃ j, g (z i) = z j)
    (trans : ∀ i j, ∃ g : F ≃+* F, g (z i) = z j)
    (eqv : ∀ (g : F ≃+* F) i j, g (z i) = z j → g ∘ W i = W j) :
    TransitiveRows W := by
  intro i j
  obtain ⟨g,hg⟩ := trans i j
  choose p hp using stable g
  have inj : Function.Injective p := by
    intro a b h
    exact hinj (g.injective (by rw [hp, hp, h]))
  let π := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, rfl⟩)
  exact ⟨⟨π, g, fun a => eqv g a (p a) (hp a)⟩, hinj ((hp i).symm.trans hg)⟩

variable [CharZero F] [Normal ℚ F]

theorem cyclic_symmetry {n : ℕ} (hp : n.Prime) {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (J : Fin k ↪ Fin n) (hd : d = n - 1) :
    TransitiveRows (powers d (nodes ζ J)) := by
  let : NeZero n := ⟨hp.ne_zero⟩
  let z : Fin d → F := fun i => ζ ^ (i.val + 1)
  apply transitive_of_roots z
  · intro a b he
    exact Fin.ext (Nat.succ.inj (hζ.pow_inj (by omega : a.val + 1 < n)
      (by omega : b.val + 1 < n) he))
  · intro g i
    have hpow : (g (z i))^n = 1 := by
      rw [← map_pow, show (z i)^n = 1 by
        unfold z
        rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow], map_one]
    obtain ⟨a, ha, he⟩ := hζ.eq_pow_of_pow_eq_one hpow
    have hn : a ≠ 0 := by
      intro hz
      rw [hz, pow_zero] at he
      have ho := g.injective (he.symm.trans (map_one g).symm)
      exact hζ.pow_ne_one_of_pos_of_lt (by omega : i.val + 1 ≠ 0) (by omega) ho
    refine ⟨⟨a-1, by omega⟩, ?_⟩
    change g (z i) = ζ ^ (a-1+1)
    rw [Nat.sub_add_cancel (by omega), he]
  · intro i j
    exact root_transport hp hζ (a := i.val + 1) (b := j.val + 1)
      (by omega) (by omega) (by omega) (by omega)
  · intro g i j he
    funext a
    change g ((ζ ^ (J a).val) ^ (i.val + 1)) = _
    unfold z at he
    simp only [powers, of_apply, nodes]
    rw [← pow_mul, Nat.mul_comm, pow_mul, map_pow, he, ← pow_mul, Nat.mul_comm, pow_mul]

/-- All algebraic changes of differential basis. No selection is assumed. -/
theorem all_bases {n h : ℕ} {K : Type*} [Field K] [CharZero K] [Algebra F K]
    {B : Matrix (Fin d) (Fin d) F} {u : Fin d → K} {e : Fin d → Fin h}
    (hp : n.Prime) (hn : 5 ≤ n) {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (J : Fin k ↪ Fin n) (hk : k < n) (hd : d = n - 1) (hh : h = n - 1 - n / 3)
    (hB : B.det ≠ 0) (hu : LinearIndependent F u) (he : Function.Surjective e) :
    let L := orbit B u e (nodes ζ J)
    LinearIndependent ℚ L.col ∧ L.rank = min (n - 1 - n / 3) k ∧ structuralRank F L = k ∧
    (L.rank = structuralRank F L ↔ k ≤ n - 1 - n / 3) ∧
    structuralRank F L - L.rank = k - (n - 1 - n / 3) := by
  let E : Fin d → Fin d := Fin.castLE (by omega : h ≤ d) ∘ e
  obtain ⟨p,g,hg,hlin⟩ := transversal (cyclic_symmetry hp hζ J hd) B hB E (by omega) le_rfl
  let U : Matrix (Fin d) (Fin d) F := Matrix.of fun i a => g a (B i (p a))
  have hcol : LinearIndependent F U.col := hlin
  have detU := ((Matrix.isUnit_iff_isUnit_det U).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr hcol))).ne_zero
  let s : Selection B e (nodes ζ J) := ⟨p, g, fun a => hg a, detU⟩
  exact cyclic_orbit hn hζ J hk hd hh s hB hu he

end Symmetry
end OrbitRanks
end
