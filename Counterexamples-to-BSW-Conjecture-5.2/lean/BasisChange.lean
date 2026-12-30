import OrbitRanks
import Mathlib.RingTheory.Localization.Module
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Variation of rational structural rank under changes of differential basis -/

noncomputable section
open Matrix
namespace OrbitRanks
namespace BasisChange

variable {K H : Type*} [Field K] [Field H] [Algebra K H]
variable {d k : ℕ}

/-- Row i is changed precisely when i < t. The exponents are 1 through d². -/
def weights (x : H) (t : ℕ) : Matrix (Fin d) (Fin d) H :=
  Matrix.of fun i a => if i.val < t then x^((finProdFinEquiv (i,a)).val+1) else 0

def change (x : H) (t : ℕ) : Matrix (Fin d) (Fin d) H :=
  1 + weights x t

private def idx : Option (Fin d × Fin d) → Fin (d*d+1)
  | none => 0
  | some p => (finProdFinEquiv p).succ

private lemma idx_inj : Function.Injective (idx (d := d)) := by
  intro x y
  cases x <;> cases y <;> simp [idx]
  exact (Fin.succ_ne_zero _).symm

theorem coefficients {x : H}
    (hx : LinearIndependent K (fun i : Fin (d*d+1) => x^i.val))
    (c : K) (b : Fin d → Fin d → K)
    (he : algebraMap K H c + ∑ i, ∑ a, algebraMap K H (b i a) *
      x^((finProdFinEquiv (i,a)).val+1) = 0) :
    c = 0 ∧ ∀ i a, b i a = 0 := by
  let v : Option (Fin d × Fin d) → K := fun o => match o with
    | none => c
    | some p => b p.1 p.2
  have f := Fintype.linearIndependent_iff.mp (hx.comp idx idx_inj) v
  have hv : ∀ j, v j = 0 := by
    apply f
    simpa only [Fintype.sum_option, Fintype.sum_prod_type, Function.comp_apply,
      v,idx,Fin.val_succ,Fin.val_zero,pow_zero,Algebra.smul_def,mul_one] using he
  exact ⟨hv none,fun i a => hv (some (i,a))⟩

theorem change_det {x : H} (hx : LinearIndependent K (fun i : Fin (d*d+1) => x^i.val))
    (t : ℕ) : (change (d := d) x t).det ≠ 0 := by
  let u : Fin d → H := fun i => if i.val < t then x^(d*i.val) else 0
  let v : Fin d → H := fun a => x^(a.val+1)
  have fact : weights x t = replicateCol Unit u * replicateRow Unit v := by
    ext i a
    simp only [weights, of_apply, mul_apply, Fintype.sum_unique, replicateCol_apply,
      replicateRow_apply,u,v]
    split
    · change x^(a.val + d*i.val + 1) = _
      rw [← pow_add, show a.val+d*i.val+1 = d*i.val+(a.val+1) by omega]
    · simp
  rw [change, fact, det_one_add_replicateCol_mul_replicateRow]
  intro h
  let b : Fin d → Fin d → K := fun i a => if a = i then (if i.val < t then 1 else 0) else 0
  apply one_ne_zero (α := K)
  apply (coefficients hx 1 b ?_).1
  rw [map_one]
  convert h using 2
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · change _ * x^(i.val+d*i.val+1) = _
    by_cases hi : i.val < t
    · simp [b,u,v,hi, ← pow_add,show i.val+d*i.val+1 = i.val+1+d*i.val by omega]
    · simp [b,u,v,hi]
  · intro a _ ha; simp [b,ha]
  · simp

variable [CharZero K] [CharZero H]

def transformed (x : H) (t : ℕ) (M : Matrix (Fin d) (Fin k) K) :=
  change x t * M.map (algebraMap K H)

theorem free_entries {x : H} (hx : LinearIndependent K (fun i : Fin (d*d+1) => x^i.val))
    {M : Matrix (Fin d) (Fin k) K} (hm : LinearIndependent ℚ M.col)
    (C : Matrix (Fin d) (Fin k) ℚ) (hc : pairing C (transformed x d M) = 0) :
    C = 0 := by
  let b : Fin d → Fin d → K := fun i a => ∑ j, (C i j : K) * M a j
  have form : pairing C (transformed x d M) = algebraMap K H (pairing C M) +
      ∑ i, ∑ a, algebraMap K H (b i a) * x^((finProdFinEquiv (i,a)).val+1) := by
    rw [transformed, change, Matrix.add_mul, Matrix.one_mul]
    simp only [pairing, Matrix.add_apply, _root_.mul_add, Finset.sum_add_distrib, map_apply,
      map_sum,map_mul,map_ratCast,b]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_apply,weights,of_apply,if_pos i.isLt,map_apply,Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [form] at hc
  have hb := (coefficients hx _ b hc).2
  ext i j
  refine Fintype.linearIndependent_iff.mp hm (C i) ?_ j
  ext a
  simpa only [Finset.sum_apply,Pi.smul_apply,Rat.smul_def,col_apply,Pi.zero_apply,b] using hb i a


omit [CharZero K] [CharZero H] in
private lemma witness_rank : ∃ W : Matrix (Fin d) (Fin k) ℚ, W.rank = min d k := by
  let W : Matrix (Fin d) (Fin k) ℚ := Matrix.of fun i j => if i.val = j.val then 1 else 0
  refine ⟨W,le_antisymm (le_min (rank_le_height _) (rank_le_width _)) ?_⟩
  let a := Fin.castLE (min_le_left d k)
  let b := Fin.castLE (min_le_right d k)
  have eq : W.submatrix a b = 1 := by
    ext i j
    simp only [W, submatrix_apply, of_apply, a, b, one_apply, Fin.val_castLE, Fin.val_inj]
  have low := rank_submatrix_le W a b
  rwa [eq, rank_one, Fintype.card_fin] at low

theorem maximum_basis {x : H} (hx : LinearIndependent K (fun i : Fin (d*d+1) => x^i.val))
    {M : Matrix (Fin d) (Fin k) K} (hm : LinearIndependent ℚ M.col) :
    structuralRank ℚ (transformed x d M) = min d k := by
  obtain ⟨W,hw⟩ := witness_rank (d := d) (k := k)
  apply IsGreatest.csSup_eq
  refine ⟨⟨W,?_,hw⟩, ?_⟩
  · intro C hc
    rw [free_entries hx hm C hc]
    simp [pairing]
  · rintro _ ⟨N,_,rfl⟩
    exact le_min (rank_le_height _) (rank_le_width _)

private lemma row_bound {M N : Matrix (Fin d) (Fin k) ℚ} (s : Fin d)
    (he : ∀ i, i ≠ s → ∀ j, N i j = M i j) : N.rank ≤ M.rank + 1 := by
  let V := Submodule.span ℚ (Set.range M.row)
  have le : Submodule.span ℚ (Set.range N.row) ≤ V ⊔ Submodule.span ℚ {N.row s} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hi : i = s
    · subst i
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    · have h : N.row i = M.row i := funext (he i hi)
      rw [h]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨i,rfl⟩)
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
  apply (Submodule.finrank_mono le).trans
  by_cases h : N.row s ∈ V
  · rw [sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h))]
    exact Nat.le_succ _
  · rw [Submodule.finrank_sup_span_singleton h]

omit [CharZero K] in
theorem one_row {M N : Matrix (Fin d) (Fin k) H} (s : Fin d)
    (he : ∀ i, i ≠ s → ∀ j, N i j = M i j) :
    structuralRank ℚ N ≤ structuralRank ℚ M + 1 := by
  unfold structuralRank
  apply csSup_le
  · exact ⟨_,0,fun _ _ => by simp [pairing],rfl⟩
  rintro _ ⟨W,hw,rfl⟩
  obtain ⟨f,hf⟩ := (admissible_iff_map N W).mp hw
  have bd : (M.map f).rank ≤ structuralRank ℚ M := by
    apply le_csSup
    · refine ⟨k,?_⟩
      rintro _ ⟨Z,_,rfl⟩
      exact rank_le_width _
    · exact ⟨_,(admissible_iff_map _ _).mpr ⟨f,fun _ _ => rfl⟩,rfl⟩
  apply le_trans (b := (M.map f).rank + 1) _ (Nat.add_le_add_right bd 1)
  exact row_bound s fun i hi j => by rw [hf,he i hi,map_apply]

theorem interval {x : H} (hx : LinearIndependent K (fun i : Fin (d*d+1) => x^i.val))
    {M : Matrix (Fin d) (Fin k) K} (hm : LinearIndependent ℚ M.col)
    (s : ℕ) (lo : structuralRank ℚ (M.map (algebraMap K H)) ≤ s)
    (hi : s ≤ min d k) :
    ∃ t ≤ d, (change (d := d) x t).det ≠ 0 ∧ structuralRank ℚ (transformed x t M) = s := by
  let a := fun t => structuralRank ℚ (transformed x t M)
  have top : s ≤ a d := by rw [show a d = _ from maximum_basis hx hm]; exact hi
  have step (t : ℕ) (ht : t < d) : a (t+1) ≤ a t + 1 := by
    apply one_row ⟨t,ht⟩
    intro i h j
    have hn : i.val ≠ t := fun e => h (Fin.ext e)
    have iff : i.val < t+1 ↔ i.val < t := by omega
    simp only [transformed, mul_apply, change,Matrix.add_apply, weights, of_apply, iff]
  have search : ∀ n ≤ d, s ≤ a n → ∃ t ≤ n, a t = s := by
    intro n
    induction n with
    | zero =>
      intro _ hn
      have hh : weights (d := d) x 0 = 0 := by ext; simp [weights]
      refine ⟨0,le_rfl,le_antisymm ?_ hn⟩
      simpa only [a,transformed,change,hh,add_zero,Matrix.one_mul] using lo
    | succ n ih =>
      intro hn hs
      by_cases h : s ≤ a n
      · obtain ⟨u,hu,he⟩ := ih (by omega) h
        exact ⟨u,by omega,he⟩
      · have bd := step n hn
        exact ⟨n+1,le_rfl, by omega⟩
  obtain ⟨t,ht,he⟩ := search d le_rfl top
  exact ⟨t,ht,change_det hx t,he⟩


open Polynomial
section Local
variable (p : ℕ) [Fact p.Prime] (E : Type*) [Field E] [Algebra ℚ_[p] E]
  [FiniteDimensional ℚ_[p] E]

theorem no_power (q : ℕ) (hq : Module.finrank ℚ_[p] E < q) (b : E) :
    b^q ≠ (p : E) := by
  intro he
  have hn := congrArg (fun z => Algebra.norm ℚ_[p] z) he
  change Algebra.norm ℚ_[p] (b^q) = Algebra.norm ℚ_[p] (p : E) at hn
  rw [map_pow, ← map_natCast (algebraMap ℚ_[p] E) p, Algebra.norm_algebraMap] at hn
  have hv := congrArg Padic.valuation hn
  rw [Padic.valuation_pow, Padic.valuation_pow, Padic.valuation_p, mul_one] at hv
  have hd : (q : ℤ) ∣ (Module.finrank ℚ_[p] E : ℤ) := ⟨_,hv.symm⟩
  exact (Nat.not_le.mpr hq) (Nat.le_of_dvd Module.finrank_pos (by exact_mod_cast hd))

include p in
theorem large_degree [Algebra E H] (ι : AlgebraicClosure ℚ →ₐ[ℚ] H)
    (d : ℕ) : ∃ a : AlgebraicClosure ℚ,
      LinearIndependent E (fun i : Fin (d*d+1) => (ι a)^i.val) := by
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (max (d*d+1) (Module.finrank ℚ_[p] E+1))
  obtain ⟨hq1,hq2⟩ := max_le_iff.mp hq
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (p : AlgebraicClosure ℚ) hprime.pos
  have ir := X_pow_sub_C_irreducible_of_prime hprime (no_power p E q hq2)
  have van : aeval (ι a) (X^q - C (p : E)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, ← map_pow, ha, map_natCast, map_natCast, sub_self]
  have eq : (minpoly E (ι a)).natDegree = q := by
    rw [← minpoly.eq_of_irreducible_of_monic ir van (monic_X_pow_sub_C _ hprime.ne_zero),
      natDegree_X_pow_sub_C]
  have le : d*d+1 ≤ (minpoly E (ι a)).natDegree := by rwa [eq]
  exact ⟨a,(linearIndependent_pow (K := E) (ι a)).comp (Fin.castLE le) (Fin.castLE_injective _)⟩

end Local

private lemma change_map (ι : AlgebraicClosure ℚ →ₐ[ℚ] H)
    (x : AlgebraicClosure ℚ) (t : ℕ) :
    (change (d := d) x t).map ι = change (ι x) t := by
  ext i a
  simp [change,weights,one_apply,apply_ite ι]

/-- Any intermediate structural rank from the starting value to the maximal
one occurs under an invertible change of basis over the algebraic numbers. -/
theorem padic_interval {p : ℕ} [Fact p.Prime]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p)
    (M : Matrix (Fin d) (Fin k) (PadicAlgCl p)) (hm : LinearIndependent ℚ M.col)
    (s : ℕ) (lo : structuralRank ℚ M ≤ s) (hi : s ≤ min d k) :
    ∃ B : Matrix (Fin d) (Fin d) (AlgebraicClosure ℚ), B.det ≠ 0 ∧
      structuralRank ℚ (B.map ι * M) = s := by
  let S := Set.range (fun a : Fin d × Fin k => M a.1 a.2)
  let E := IntermediateField.adjoin ℚ_[p] S
  have : Finite S := Set.finite_range _
  have : FiniteDimensional ℚ_[p] E :=
    IntermediateField.finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  let M₀ : Matrix (Fin d) (Fin k) E :=
    Matrix.of fun i j => ⟨M i j, IntermediateField.subset_adjoin ℚ_[p] S ⟨(i,j),rfl⟩⟩
  have eq : M₀.map (algebraMap E (PadicAlgCl p)) = M := rfl
  have hm₀ : LinearIndependent ℚ M₀.col := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    apply Fintype.linearIndependent_iff.mp hm c _ j
    ext i
    have h := congrArg (algebraMap E (PadicAlgCl p)) (congrFun hc i)
    simp only [Finset.sum_apply,Pi.smul_apply,Rat.smul_def,col_apply,Pi.zero_apply,
      map_sum,map_zero,map_mul,map_ratCast] at h ⊢
    exact h
  obtain ⟨a,ha⟩ := large_degree p E ι d
  obtain ⟨t,_,ht,hr⟩ := interval ha hm₀ s (by rw [eq]; exact lo) hi
  refine ⟨change a t,?_,?_⟩
  · intro he
    apply ht
    rw [← change_map]
    change (ι.toRingHom.mapMatrix (change (d := d) a t)).det = 0
    rw [← RingHom.map_det, he,map_zero]
  · rw [change_map]
    exact hr


theorem pencil_exists (M : Matrix (Fin d) (Fin k) H) :
    ∃ (s : ℕ) (A : Fin s → Matrix (Fin d) (Fin k) ℚ) (β : Fin s → H),
      LinearIndependent ℚ β ∧ M = pencil A β := by
  let S := Set.range (fun ij : Fin d × Fin k => M ij.1 ij.2)
  let V := Submodule.span ℚ S
  have : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  let b := Module.finBasis ℚ V
  let a : Fin d → Fin k → V := fun i j => ⟨M i j, Submodule.subset_span ⟨(i,j),rfl⟩⟩
  let N := fun t => Matrix.of fun i j => b.repr (a i j) t
  refine ⟨_, N,V.subtype ∘ b, b.linearIndependent.map' _ V.ker_subtype, ?_⟩
  ext i j
  have h := congrArg V.subtype (b.sum_repr (a i j))
  simp only [map_sum,map_smul] at h
  exact h.symm

theorem universal_bounds (M : Matrix (Fin d) (Fin k) H) :
    M.rank ≤ structuralRank ℚ M ∧ structuralRank ℚ M ≤ min d k := by
  obtain ⟨s,A,β,hb,rfl⟩ := pencil_exists M
  rw [bsw_equivalence A β hb]
  obtain ⟨⟨x,hx⟩,upper⟩ := maximum_generic (F := H) A
  refine ⟨upper ⟨β,rfl⟩,?_⟩
  rw [← hx]
  exact le_min (rank_le_height _) (rank_le_width _)

theorem all_bases_iff {p : ℕ} [Fact p.Prime]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p)
    (M : Matrix (Fin d) (Fin k) (PadicAlgCl p)) (hm : LinearIndependent ℚ M.col) :
    (∀ B : Matrix (Fin d) (Fin d) (AlgebraicClosure ℚ), B.det ≠ 0 →
      (B.map ι * M).rank = structuralRank ℚ (B.map ι * M)) ↔ M.rank = min d k := by
  have hr (B : Matrix (Fin d) (Fin d) (AlgebraicClosure ℚ)) (hb : B.det ≠ 0) :
      (B.map ι * M).rank = M.rank := by
    apply rank_mul_eq_right_of_det_ne_zero
    change (ι.toRingHom.mapMatrix B).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero ι.toRingHom).mpr hb
  constructor
  · intro h
    obtain ⟨B,hb,he⟩ := padic_interval ι M hm _ (universal_bounds M).2 le_rfl
    rw [← hr B hb,h B hb,he]
  · intro h B hb
    exact le_antisymm (universal_bounds _).1 ((universal_bounds _).2.trans (hr B hb |>.trans h).ge)

theorem independent_logs {G : Type*} [AddCommGroup G] (L : G →+ (Fin d → H))
    (kernel : ∀ x, L x = 0 → IsOfFinAddOrder x) (X : Fin k → G)
    (full : LinearIndependent ℤ X) : LinearIndependent ℚ (L ∘ X) := by
  have hi : LinearIndependent ℤ (L ∘ X) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have hz : L (∑ a, c a • X a) = 0 := by
      simpa only [map_sum,map_zsmul,Function.comp_apply] using hc
    obtain ⟨m,hm,he⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp (kernel _ hz)
    have eq : ∑ a, (m*c a) • X a = 0 := by simpa only [Finset.smul_sum,mul_smul] using he
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp full _ eq j)).resolve_left hm
  exact hi.localization ℚ (nonZeroDivisors ℤ)

end BasisChange
end OrbitRanks
