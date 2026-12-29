import UniformCoverChart

/-! A modular compactification and its universal disk covering.
The input is geometric. It includes neither a developing map nor any
formula or differential equation for the filled metric. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology UpperHalfPlane CongruenceSubgroup
open scoped Manifold ContDiff
namespace Fill.Surface
open UniformCover

/-- Classical data for the compactification of the principal modular curve.
The projection identifies precisely Γ(N)-orbits. Near infinity, its germ in
the coordinate `q = exp(2πiz/N)` extends unramified across zero. The other
cusps are obtained by modular transformations of this one. -/
structure ModularCompactification (N : ℕ) where
  Curve : Type
  [top : TopologicalSpace Curve]
  [hausdorff : T2Space Curve]
  [compact : CompactSpace Curve]
  [charts : ChartedSpace ℂ Curve]
  [complex : IsManifold 𝓘(ℂ) ω Curve]
  proj : ℍ → Curve
  fibres : ∀ z w : ℍ, proj z = proj w ↔ ∃ γ ∈ Gamma N, z = γ • w
  interior : ∀ z : ℍ, RegularAt (proj ∘ ofComplex) (z : ℂ)
  cusp : ℂ → Curve
  center : RegularAt cusp 0
  agreement : ∀ᶠ w : ℂ in 𝓝 0, ∀ z : ℍ, qmap N z = w → cusp w = proj z
  act : G → Curve ≃ₜ Curve
  hol : ∀ g, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (act g)
  induced : ∀ (g : G) (z : ℍ), proj (g • z) = act g (proj z)
  boundary : (range proj)ᶜ = range (fun g : G => act g (cusp 0))

attribute [instance] ModularCompactification.top ModularCompactification.hausdorff
  ModularCompactification.compact ModularCompactification.charts ModularCompactification.complex

namespace ModularCompactification

variable {N : ℕ} (m : ModularCompactification N)

def diskChart := UniformCover.extend N m.proj (m.cusp 0)

theorem invariant (γ : G) (hγ : γ ∈ Gamma N) (z : ℍ) : m.proj (γ • z) = m.proj z :=
  (m.fibres _ _).mpr ⟨γ,hγ,rfl⟩

theorem at_center : m.diskChart origin = m.cusp 0 := by
  simp [diskChart, UniformCover.extend, origin]

variable [NeZero N]

theorem projects (z : ℍ) : m.diskChart (q N z) = m.proj z :=
  extend_q m.invariant _ _

theorem immersion : Unramified m.diskChart :=
  extend_unramified m.invariant m.interior m.center m.agreement

theorem action : Extends N m.diskChart := by
  refine fun g => ⟨m.act g, m.hol g, fun z => ?_⟩
  rw [m.projects, m.projects, m.induced]

end ModularCompactification

/-- The classical uniformization input is a surjective holomorphic covering
of the compact curve by the open disk. -/
structure ModularCover (N : ℕ) extends ModularCompactification N where
  p : D → Curve
  covering : IsCoveringMap p
  onto : Function.Surjective p
  unramified : ∀ x : D, deriv (UniformCover.coord p x) (x : ℂ) ≠ 0

namespace ModularCover

variable {N : ℕ} (m : ModularCover N)

theorem cover_regular : Unramified m.p := ⟨m.covering.continuous,m.unramified⟩

variable [NeZero N]

theorem developing :
    ∃ v : D → D, (∀ x, m.p (v x) = m.diskChart x) ∧
      Disc.Immersion (ambient v) ∧ EquivariantDisk N (ambient v) :=
  UniformCover.develop m.covering m.onto m.cover_regular m.immersion m.action

def lift : D → D := m.developing.choose

theorem lift_projects (x : D) : m.p (m.lift x) = m.diskChart x :=
  m.developing.choose_spec.1 x

theorem lift_at_center : m.p (m.lift origin) = m.cusp 0 :=
  (m.lift_projects _).trans m.at_center

theorem lift_on_interior (z : ℍ) : m.p (m.lift (q N z)) = m.proj z :=
  (m.lift_projects _).trans (m.projects z)

def f := ambient m.lift

theorem disc : Disc.Immersion m.f := m.developing.choose_spec.2.1

theorem equivariant : EquivariantDisk N m.f := m.developing.choose_spec.2.2

def F : X → ℝ := ratioOnBase (m.equivariant.modular (NeZero.pos N) m.disc)

theorem uniformized : Uniformized N m.F :=
  uniformized_equivariant (NeZero.pos N) m.disc m.equivariant

theorem density (z : ℍ) :
    Real.exp (-m.F (pr z)) / z.im = Disc.pullback (diskLift N m.f) z :=
  logRatio_density (NeZero.pos N) m.disc z

end ModularCover
end Fill.Surface
