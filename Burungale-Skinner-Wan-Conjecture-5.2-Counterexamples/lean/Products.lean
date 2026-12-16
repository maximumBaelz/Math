import DyadicCurve

/-! # Products of the explicit graph at the prime 2 -/

noncomputable section
open Matrix Filter Topology
open scoped Classical
namespace OrbitRanks.DyadicCurve
variable {m k : ℕ}
abbrev PairIndex (m : ℕ) := Fin m × Fin 2

def label (J : Fin k ↪ PairIndex m) (a : Fin k) : Fin m := (J a).1

def blocks (j v : L) (J : Fin k ↪ PairIndex m) : Matrix (Fin (m*2)) (Fin k) L :=
  Matrix.of fun r a =>
    let p := finProdFinEquiv.symm r
    if p.1 = (J a).1 then graph j v p.2 (J a).2 else 0

lemma blocks_at (j v : L) (J : Fin k ↪ PairIndex m) (p : PairIndex m) (a : Fin k) :
    blocks j v J (finProdFinEquiv p) a =
      if p.1 = (J a).1 then graph j v p.2 (J a).2 else 0 := by
  simp only [blocks, of_apply, Equiv.symm_apply_apply]

/-- Every column has a pivot missed by the other columns. -/
private theorem separate {α β : Type*} [Fintype α] (f : α → β → L) (p : α → β)
    (nz : ∀ a, f a (p a) ≠ 0) (zero : ∀ a b, a ≠ b → f a (p b) = 0) :
    LinearIndependent L f := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc b
  have ht := congrFun hc (p b)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
  rw [Finset.sum_eq_single b] at ht
  · exact (mul_eq_zero.mp ht).resolve_right (nz b)
  · intro a _ h
    rw [zero a b h, mul_zero]
  · simp

private theorem rank_cols {d k : ℕ} (M : Matrix (Fin d) (Fin k) L)
    (h : LinearIndependent L M.col) : M.rank = k := by
  simpa only [Fintype.card_fin, Set.finrank, rank_eq_finrank_span_cols] using
    (linearIndependent_iff_card_eq_finrank_span.mp h).symm

def coeffs (J : Fin k ↪ PairIndex m) (t : Fin 2) :
    Matrix (Fin (m*2)) (Fin k) ℚ :=
  Matrix.of fun r a =>
    let p := finProdFinEquiv.symm r
    if p.1 = (J a).1 then graphCoeffs t p.2 (J a).2 else 0

lemma blocks_pencil (j v : L) (J : Fin k ↪ PairIndex m) :
    blocks j v J = pencil (coeffs J) ![v,j*v] := by
  ext r a
  rw [blocks, of_apply, graph_pencil]
  simp [pencil, coeffs]

private lemma diagonal_witness (J : Fin k ↪ PairIndex m) (p : PairIndex m) (a : Fin k) :
    pencil (coeffs J) ![(1 : L), 0] (finProdFinEquiv p) a =
      if p = J a then (if p.2 = 0 then 1 else -1) else 0 := by
  obtain ⟨b,c⟩ := p
  simp only [pencil, coeffs, of_apply, Equiv.symm_apply_apply, Prod.ext_iff]
  generalize (J a).2 = e
  revert c e
  by_cases h : b = (J a).1 <;> simp [Fin.forall_fin_two, Fin.sum_univ_two, graphCoeffs, Rat.smul_def, h]

def occupied (J : Fin k ↪ PairIndex m) := Finset.univ.image (label J)

def direction (j : L) (b : Fin m) (r : Fin (m*2)) : L :=
  let p := (finProdFinEquiv.symm r : PairIndex m)
  if p.1 = b then (if p.2 = 0 then 1 else j) else 0

lemma direction_at (j : L) (b c : Fin m) :
    direction j b (finProdFinEquiv (c,0)) = if c = b then 1 else 0 := by
  simp only [direction, Equiv.symm_apply_apply, if_true]

theorem column_direction {j : L} (hj : j*j = -1) (v : L)
    (J : Fin k ↪ PairIndex m) (a : Fin k) :
    (blocks j v J).col a = (if (J a).2 = 0 then v else j*v) • direction j (label J a) := by
  ext r
  obtain ⟨⟨b,c⟩,rfl⟩ := finProdFinEquiv.surjective r
  simp only [Matrix.col_apply, blocks_at, Pi.smul_apply, smul_eq_mul, label, direction,
    Equiv.symm_apply_apply]
  by_cases h : b = (J a).1
  · simp only [if_pos h]
    generalize (J a).2 = e
    revert c e
    simp [Fin.forall_fin_two, graph, mul_comm v j]
    rw [mul_assoc, mul_comm v j, ← mul_assoc, hj, neg_one_mul]
  · simp [h]

theorem blocks_rank {j v : L} (hj : j*j = -1) (hv : v ≠ 0) (J : Fin k ↪ PairIndex m) :
    (blocks j v J).rank = (occupied J).card := by
  have hn : j ≠ 0 := by intro hz; simp [hz] at hj
  let f : occupied J → Fin (m*2) → L := fun b => direction j b.val
  have hlin : LinearIndependent L f := by
    refine separate f (fun b => finProdFinEquiv (b.val,0)) ?_ ?_
    · intro b
      simp [f, direction_at]
    · intro a b h
      have ne : b.val ≠ a.val := fun e => h (Subtype.ext e.symm)
      simp [f, direction_at, ne]
  have heq : Submodule.span L (Set.range (blocks j v J).col) =
      Submodule.span L (Set.range f) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      rw [column_direction hj]
      apply Submodule.smul_mem
      exact Submodule.subset_span
        ⟨⟨label J a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨b, rfl⟩
      obtain ⟨a, _, he⟩ := Finset.mem_image.mp b.property
      have hs : (if (J a).2 = 0 then v else j*v) ≠ 0 := by split <;> simp [hv,hn]
      have hmem : (blocks j v J).col a ∈ Submodule.span L (Set.range (blocks j v J).col) :=
        Submodule.subset_span ⟨a,rfl⟩
      rw [column_direction hj, he] at hmem
      exact (Submodule.smul_mem_iff _ hs).mp hmem
  rw [rank_eq_finrank_span_cols, heq]
  simpa only [Fintype.card_coe, Set.finrank] using
    (linearIndependent_iff_card_eq_finrank_span.mp hlin).symm

theorem blocks_full (J : Fin k ↪ PairIndex m) :
    (pencil (coeffs J) ![(1 : L), 0]).rank = k := by
  apply rank_cols
  refine separate _ (fun a => finProdFinEquiv (J a)) ?_ ?_
  · intro a
    rw [Matrix.col_apply, diagonal_witness, if_pos rfl]
    split <;> simp
  · intro a b h
    rw [Matrix.col_apply, diagonal_witness, if_neg (J.injective.ne h.symm)]

theorem blocks_structural {j v : L} (hj : j*j = -1) (hv : v ≠ 0)
    (J : Fin k ↪ PairIndex m) : structuralRank L (blocks j v J) = k := by
  rw [blocks_pencil]
  refine structuralRank_of_full ?_ (blocks_full J)
  rw [admissible_iff_pencil _ _ (graph_basis hj hv)]
  exact ⟨_, rfl⟩

theorem blocks_generic (J : Fin k ↪ PairIndex m) : genericRank (coeffs J) = k := by
  obtain ⟨j,hj⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : L) (by decide : 0 < 2)
  rw [pow_two] at hj
  have hb := graph_basis hj (one_ne_zero : (1:L) ≠ 0)
  rw [← bsw_equivalence (F := L) (coeffs J) _ hb, ← blocks_pencil]
  exact blocks_structural hj one_ne_zero J

theorem blocks_iff {j v : L} (hj : j*j = -1) (hv : v ≠ 0)
    (J : Fin k ↪ PairIndex m) :
    (blocks j v J).rank = structuralRank L (blocks j v J) ↔ Function.Injective (label J) := by
  rw [blocks_structural hj hv, blocks_rank hj hv, occupied]
  simpa using (Finset.card_image_iff (s := Finset.univ) (f := label J))

/-- The n-th factor of the pair indexed by p. -/
def family (i : K) (hi : i^2 = -1) (p : PairIndex m) (n : Fin m) : Pt × Pt :=
  if n = p.1 then data i hi p.2 else 0

theorem family_independent (ι : K →ₐ[ℚ] L) (i : K) (hi : i^2 = -1) :
    LinearIndependent ℤ (family (m := m) i hi) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc p
  have h := congrFun hc p.1
  rw [Fintype.sum_prod_type, Finset.sum_apply, Finset.sum_eq_single p.1] at h
  · have hh : ∑ b : Fin 2, c (p.1,b) • data i hi b = 0 := by
      simpa [Finset.sum_apply, family] using h
    exact Fintype.linearIndependent_iff.mp (dyadic_pair ι i hi).1 (fun b => c (p.1,b)) hh p.2
  · intro b _ hb
    simp [Finset.sum_apply, family, hb.symm, zsmul_zero]
  · simp

def factor (p : PairIndex m) (A : Fin m → Pt × Pt) : Pt :=
  if p.2 = 0 then (A p.1).1 else (A p.1).2

/-- Each product entry is certified either by the origin or by a nonzero limit. -/
def Certified (ι : K →ₐ[ℚ] L) (A : Pt) (v : L) : Prop :=
  (A = 0 ∧ v = 0) ∨ HasLog ι A v

theorem Certified.value {ι : K →ₐ[ℚ] L} {A : Pt} {v : L} (hc : Certified ι A v)
    {f : Pt →+ L} (hf : Normalized ι f) : f A = v := by
  rcases hc with ⟨rfl,rfl⟩ | h
  · exact map_zero _
  · exact h.unique hf

def ProductLogs (ι : K →ₐ[ℚ] L) (X : Fin k → Fin m → Pt × Pt)
    (M : Matrix (Fin (m*2)) (Fin k) L) : Prop :=
  ∀ p a, Certified ι (factor p (X a)) (M (finProdFinEquiv p) a)

theorem block_logs (ι : K →ₐ[ℚ] L) (i : K) (hi : i^2 = -1) {v : L}
    (hv : HasLog ι P v) (J : Fin k ↪ PairIndex m) :
    ProductLogs ι (family i hi ∘ J) (blocks (ι i) v J) := by
  rintro ⟨b,c⟩ a
  rw [blocks_at]
  simp only [Function.comp_apply, factor, family]
  by_cases h : b = (J a).1
  · right
    simp only [if_pos h]
    generalize (J a).2 = e
    revert c e
    simp only [Fin.forall_fin_two]
    exact ⟨⟨hv, hv.companion i hi⟩, ⟨hv.companion i hi, hv.opposite⟩⟩
  · left
    simp [h]

/-- The product theorem, for every selection of distinct columns and every embedding.
No results on analytic subgroups or simplicity are required. -/
theorem product_theorem (ι : K →ₐ[ℚ] L) (i : K) (hi : i^2 = -1)
    (J : Fin k ↪ PairIndex m) :
    let X := family i hi ∘ J
    LinearIndependent ℤ X ∧ ∃ M : Matrix (Fin (m*2)) (Fin k) L,
      ProductLogs ι X M ∧ M.rank = (occupied J).card ∧ structuralRank L M = k ∧
      (M.rank = structuralRank L M ↔ Function.Injective (label J)) ∧
      ∀ f : Pt →+ L, Normalized ι f →
        ∀ p a, f (factor p (X a)) = M (finProdFinEquiv p) a := by
  obtain ⟨v, hv⟩ := P_hasLog ι
  have hj : ι i * ι i = -1 := by rw [← map_mul, ← pow_two, hi, map_neg, map_one]
  have hc := block_logs ι i hi hv J
  exact ⟨(family_independent ι i hi).comp J J.injective,
    blocks (ι i) v J, hc, blocks_rank hj hv.2.2 J, blocks_structural hj hv.2.2 J,
    blocks_iff hj hv.2.2 J, fun _ hf p a => (hc p a).value hf⟩

/-- Closed unbounded-gap family on E^(2m), including the ordinary and generic ranks. -/
theorem arbitrary_gap (m : ℕ) :
    ∃ (ι : K →ₐ[ℚ] L) (X : Fin (m*2) → Fin m → Pt × Pt)
      (M : Matrix (Fin (m*2)) (Fin (m*2)) L),
      LinearIndependent ℤ X ∧ ProductLogs ι X M ∧
      M.rank = m ∧ structuralRank L M = m*2 ∧ structuralRank L M - M.rank = m := by
  let : Algebra.IsAlgebraic ℚ K := AlgebraicClosure.isAlgebraic ℚ
  let ι : K →ₐ[ℚ] L := IsAlgClosed.lift
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0 < 2)
  let J : Fin (m*2) ↪ PairIndex m := finProdFinEquiv.symm.toEmbedding
  have ho : occupied J = Finset.univ := by
    ext b
    simp only [occupied, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    refine ⟨finProdFinEquiv (b, (0 : Fin 2)), ?_⟩
    change (finProdFinEquiv.symm (finProdFinEquiv (b, (0 : Fin 2))) : PairIndex m).1 = b
    rw [Equiv.symm_apply_apply]
  obtain ⟨hx,M,hlog,hr,hs,_⟩ := product_theorem ι i hi J
  rw [ho, Finset.card_univ, Fintype.card_fin] at hr
  exact ⟨ι, family i hi ∘ J, M, hx, hlog, hr, hs, by omega⟩

end OrbitRanks.DyadicCurve
end
