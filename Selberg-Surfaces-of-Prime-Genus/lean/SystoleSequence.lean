import SystoleTrace
import ABridge

/-!
# A single sequence with growing prime genus and systole

Each selection is made with genus bound equal to the preceding genus,
and the lower bound on the length of every essential loop exceeds the
index. The resulting two limits hold along the same sequence.
-/

set_option autoImplicit false
noncomputable section
open Filter
namespace Selberg

structure PrimeSequence (P : ℝ → Prop) where
  genus : ℕ → ℕ
  group : ℕ → Lattice
  eigenvalue : ℕ → ℝ
  prime : ∀ n, (genus n).Prime
  closed : ∀ n, ClosedSurface (group n)
  realizes : ∀ n, HasGenus (group n) (genus n)
  first : ∀ n, First (group n) (eigenvalue n)
  gap : ∀ n, P (eigenvalue n)
  increasing : StrictMono genus
  genus_limit : Tendsto genus atTop atTop
  systole_limit : Tendsto (fun n => systole (group n)) atTop atTop

theorem growing_of_selection {P : ℝ → Prop}
    (select : ∀ (B : ℕ) (R : ℝ), ∃ (p : ℕ) (Γ : Lattice) (μ : ℝ),
      B < p ∧ p.Prime ∧ ClosedSurface Γ ∧ HasGenus Γ p ∧ First Γ μ ∧
        P μ ∧ LongMoves Γ R) :
    Nonempty (PrimeSequence P) := by
  choose p G u h using select
  let b : ℕ → ℕ := Nat.rec 0 (fun n prev => p prev (n:ℝ))
  let g (n : ℕ) := p (b n) (n:ℝ)
  let A (n : ℕ) := G (b n) (n:ℝ)
  let m (n : ℕ) := u (b n) (n:ℝ)
  have hs (n : ℕ) : b n < g n ∧ (g n).Prime ∧ ClosedSurface (A n) ∧
      HasGenus (A n) (g n) ∧ First (A n) (m n) ∧ P (m n) ∧ LongMoves (A n) n :=
    h (b n) n
  have mono : StrictMono g := strictMono_nat_of_lt_succ (fun n => (hs (n+1)).1)
  have hsys (n : ℕ) : (n:ℝ) < systole (A n) :=
    (longMoves_iff_systole (hs n).2.2.1 _).mp (hs n).2.2.2.2.2.2
  exact ⟨⟨g,A,m,fun n => (hs n).2.1,fun n => (hs n).2.2.1,
    fun n => (hs n).2.2.2.1,fun n => (hs n).2.2.2.2.1,fun n => (hs n).2.2.2.2.2.1,
    mono,mono.tendsto_atTop,tendsto_atTop_mono (fun n => (hsys n).le)
      tendsto_natCast_atTop_atTop⟩⟩

theorem growing_reduced (ex : OrderExistence orderFamily) (vol : CovolumeFormula)
    (gb : GaussBonnet) (sp : CompactSpectrum) (jl : NewTrace.Correspondence)
    (fd : NewTrace.Fibres) (gln : Interface.Forms) :
    Nonempty (PrimeSequence (fun μ => 1/4 < μ)) :=
  growing_of_selection (large_reduced ex vol gb sp jl fd gln)

end Selberg
