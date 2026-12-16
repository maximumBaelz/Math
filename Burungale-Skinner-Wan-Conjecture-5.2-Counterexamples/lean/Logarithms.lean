import Products

/-!
# The logarithm as a function on the domain of the doubling limit

The argument uses only points where the normalized local parameter converges
to an element of the algebraic closure of the local field. The type of the
function requires a proof of convergence. There is no default value off that
domain. The final statement uses the function-field rank directly.
-/

noncomputable section
open Filter Topology
open scoped Classical
namespace OrbitRanks.DyadicCurve

variable {m k : ℕ} {ι : K →ₐ[ℚ] L} {A : Pt} {v : L}

def InDomain (ι : K →ₐ[ℚ] L) (A : Pt) : Prop :=
  Tendsto (R (embed ι) A) atTop (𝓝 0) ∧
    ∃ z : L, Tendsto (U (embed ι) A) atTop (𝓝 (inc z))

def localLog (ι : K →ₐ[ℚ] L) (A : Pt) (h : InDomain ι A) : L :=
  Classical.choose h.2

theorem localLog_limit (h : InDomain ι A) :
    Tendsto (U (embed ι) A) atTop (𝓝 (inc (localLog ι A h))) :=
  Classical.choose_spec h.2

theorem Certified.domain (h : Certified ι A v) : InDomain ι A := by
  rcases h with ⟨rfl,rfl⟩ | h
  · refine ⟨?_,0,?_⟩
    · unfold R; simp [show r 0 = 0 from rfl]
    · unfold U T; simp [show t 0 = 0 from rfl]
  · exact ⟨h.1,v,h.2.1⟩

theorem Certified.eval (h : Certified ι A v) (hd : InDomain ι A) :
    localLog ι A hd = v := by
  apply inc.injective
  apply tendsto_nhds_unique (localLog_limit hd)
  rcases h with ⟨rfl,rfl⟩ | h
  · unfold U T; simp [show t 0 = 0 from rfl]
  · exact h.2.1

def OnProduct (ι : K →ₐ[ℚ] L) (X : Fin k → Fin m → Pt × Pt) : Prop :=
  ∀ p a, InDomain ι (factor p (X a))

def logMatrix (ι : K →ₐ[ℚ] L) (X : Fin k → Fin m → Pt × Pt)
    (h : OnProduct ι X) : Matrix (Fin (m*2)) (Fin k) L :=
  Matrix.of fun b a =>
    localLog ι (factor (finProdFinEquiv.symm b) (X a)) (h _ _)

theorem logMatrix_at {X : Fin k → Fin m → Pt × Pt} (h : OnProduct ι X)
    (p : PairIndex m) (a : Fin k) :
    logMatrix ι X h (finProdFinEquiv p) a = localLog ι (factor p (X a)) (h p a) := by
  simp only [logMatrix, Matrix.of_apply, Equiv.symm_apply_apply]

/-- The entire product theorem, with the locally defined function on the left
and the symbolic rank over the rational function field on the right. -/
theorem product_logarithms (ι : K →ₐ[ℚ] L) (i : K) (hi : i^2 = -1)
    (J : Fin k ↪ PairIndex m) :
    let X := family i hi ∘ J
    LinearIndependent ℤ X ∧ ∃ h : OnProduct ι X,
      let M := logMatrix ι X h
      (∃ β : Fin 2 → L, LinearIndependent ℚ β ∧ M = pencil (coeffs J) β) ∧
      M.rank = (occupied J).card ∧ genericRank (coeffs J) = k ∧
      structuralRank ℚ M = genericRank (coeffs J) ∧
      (M.rank = genericRank (coeffs J) ↔ Function.Injective (label J)) ∧
      ∀ f : Pt →+ L, Normalized ι f →
        ∀ p a, f (factor p (X a)) = M (finProdFinEquiv p) a := by
  let X := family (m := m) i hi ∘ J
  obtain ⟨w,hw⟩ := P_hasLog ι
  have hj : ι i * ι i = -1 := by rw [← map_mul, ← pow_two, hi, map_neg, map_one]
  have hc := block_logs ι i hi hw J
  have h : OnProduct ι X := fun p a => (hc p a).domain
  have eq : logMatrix ι X h = blocks (ι i) w J := by
    ext b a
    obtain ⟨p,rfl⟩ := finProdFinEquiv.surjective b
    rw [logMatrix_at]
    exact (hc p a).eval _
  refine ⟨(family_independent ι i hi).comp J J.injective, h, ?_⟩
  dsimp only
  rw [eq]
  have hb := graph_basis hj hw.2.2
  refine ⟨⟨_, hb, blocks_pencil _ _ J⟩, blocks_rank hj hw.2.2 J, blocks_generic J, ?_, ?_, ?_⟩
  · rw [blocks_pencil]
    exact bsw_equivalence (coeffs J) _ hb
  · rw [blocks_rank hj hw.2.2, blocks_generic, occupied]
    simpa using (Finset.card_image_iff (s := Finset.univ) (f := label J))
  · exact fun _ hf p a => (hc p a).value hf

end OrbitRanks.DyadicCurve
