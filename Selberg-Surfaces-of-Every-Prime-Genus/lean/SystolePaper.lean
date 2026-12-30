import SystoleProduct
import SystoleSequence

/-!
# The subsequence for the discriminant progression

At step n choose T = n+3. The same prime supplies the genus and the
second ramified place. The length lower bound is effective at every
step and implies the systole limit.
-/

set_option autoImplicit false
noncomputable section
namespace Selberg
open Filter Real UpperHalfPlane

theorem order_essential_product {p T : ℕ} {Γ : Lattice} (hp : 13 < p)
    (hm : p ≡ 1 [MOD discriminantModulus T])
    (hΓ : orderFamily 13 p Γ) (cl : ClosedSurface Γ)
    {x : OrbitSurface Γ} {c : Path x x} (hc : Sys.Essential c) :
    ENNReal.ofReal (2 * arcosh (((T:ℝ)+1)/2)) ≤ Sys.length Γ c :=
  (ENNReal.ofReal_le_ofReal (order_systole_product hp hm hΓ cl)).trans
    (systole_le_loop cl hc)

theorem order_geodesic_product {p T : ℕ} {Γ : Lattice} (hp : 13 < p)
    (hm : p ≡ 1 [MOD discriminantModulus T])
    (hΓ : orderFamily 13 p Γ) (cl : ClosedSurface Γ) {x : OrbitSurface Γ}
    {c : Path x x} {u : C(unitInterval,ℍ)} (hu : Sys.Lifts c u)
    (hs : Sys.Segment u) (hne : u 1 ≠ u 0) :
    2 * arcosh (((T:ℝ)+1)/2) ≤ (Sys.length Γ c).toReal := by
  obtain ⟨g,hg⟩ := Sys.deck_endpoint hu
  rw [Sys.length_lift cl hu, hs.variation, ENNReal.toReal_ofReal dist_nonneg, ← hg]
  exact (order_systole_product hp hm hΓ cl).trans
    (systole_le_move cl g _ (by rw [hg]; exact hne))

structure DiscriminantSequence (P : ℝ → Prop) extends PrimeSequence P where
  large : ∀ n, 13 < genus n
  progression : ∀ n, genus n ≡ 1 [MOD discriminantModulus (n+3)]
  family : ∀ n, orderFamily 13 (genus n) (group n)
  bound : ∀ n, 2 * arcosh ((((n+3:ℕ):ℝ)+1)/2) ≤ systole (group n)

theorem growing_product {P : ℝ → Prop} (ex : OrderExistence orderFamily)
    (vol : CovolumeFormula) (gb : GaussBonnet) (sp : CompactSpectrum)
    (spec : ∀ {p Γ μ}, orderFamily 13 p Γ → μ ∈ PosSpectrum Γ → P μ) :
    Nonempty (DiscriminantSequence P) := by
  choose pick hpick using discriminant_prime
  let b : ℕ → ℕ := Nat.rec 0 (fun n prev => pick prev (n+3))
  let p (n : ℕ) := pick (b n) (n+3)
  have step (n : ℕ) : (p n).Prime ∧ b n < p n ∧ 13 < p n ∧
      p n ≡ 1 [MOD discriminantModulus (n+3)] := hpick (b n) (n+3)
  have hmono : StrictMono p := strictMono_nat_of_lt_succ fun n => (step (n+1)).2.1
  have cov := factor_volume vol
  have hsurf (n : ℕ) : ∃ (Γ : Lattice) (μ : ℝ), orderFamily 13 (p n) Γ ∧
      ClosedSurface Γ ∧ HasGenus Γ (p n) ∧ First Γ μ ∧ P μ := by
    have h13 : Nat.Prime 13 := by decide
    have hn := (step n).2.2.1.ne
    obtain ⟨Γ,hΓ,hd,hc⟩ := order_construction ex cov 13 (p n) h13 (step n).1 hn
    have cl := closed_of_trace order_trace h13 (.inl rfl) hΓ hd hc
    have gen := genus_of_pair cov gb (step n).1 h13 (step n).1 hn rfl hΓ cl
    obtain ⟨μ,hμ⟩ := first_of_discrete sp Γ cl
    exact ⟨Γ,μ,hΓ,cl,gen,hμ,spec hΓ hμ.1⟩
  choose G m hs using hsurf
  have hb (n : ℕ) : traceLength (n+3) ≤ systole (G n) :=
    order_systole_product (step n).2.2.1 (step n).2.2.2 (hs n).1 (hs n).2.1
  exact ⟨{
    genus := p
    group := G
    eigenvalue := m
    prime := fun n => (step n).1
    closed := fun n => (hs n).2.1
    realizes := fun n => (hs n).2.2.1
    first := fun n => (hs n).2.2.2.1
    gap := fun n => (hs n).2.2.2.2
    increasing := hmono
    genus_limit := hmono.tendsto_atTop
    systole_limit := tendsto_atTop_mono hb traceLength_tendsto
    large := fun n => (step n).2.2.1
    progression := fun n => (step n).2.2.2
    family := fun n => (hs n).1
    bound := hb }⟩

theorem growing_product_reduced (ex : OrderExistence orderFamily)
    (vol : CovolumeFormula) (gb : GaussBonnet) (sp : CompactSpectrum)
    (jl : NewTrace.Correspondence) (fd : NewTrace.Fibres) (gln : Interface.Forms) :
    Nonempty (DiscriminantSequence (fun μ => 1/4 < μ)) :=
  growing_product ex vol gb sp (fun hΓ hμ => NewTrace.gap_strict gln jl fd hΓ hμ)

theorem growing_product_weak (ex : OrderExistence orderFamily)
    (vol : CovolumeFormula) (gb : GaussBonnet) (sp : CompactSpectrum)
    (jl : NewTrace.Correspondence) (fd : NewTrace.Fibres) (s : Fill.InputS) :
    Nonempty (DiscriminantSequence (fun μ => 1/4 ≤ μ)) :=
  growing_product ex vol gb sp (fun hΓ hμ => all_positive s jl fd hΓ hμ)

end Selberg
