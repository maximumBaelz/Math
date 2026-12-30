import ESCyclicField

/-!
# Corollary 5. Cyclic extensions giving everywhere good reduction

The two main results are `InertiaData.corollary5` and `InertiaData.corollary5_rational`.
Their inputs are the local cyclic quotients, the Grunwald–Wang character extension
theorem, and the Néron–Ogg–Shafarevich criterion for a variety. The rational
case also uses the trace of the inertia generator. The divisibility argument
`InertiaData.M₀_dvd_degree` uses none of those three theorems.

## Cyclotomic degrees and inertia orders

The input is a primitive root whose sum with its inverse belongs to the centre.
The degree bound, the restriction on residue characteristics, and the list of
orders for a rational centre follow using Mathlib alone.
-/

set_option autoImplicit false
noncomputable section

namespace NumberFieldES.GoodReduction

open Module Polynomial IntermediateField

/-- The generator satisfies a quadratic over the centre. -/
theorem cyclotomic_relative_degree {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω]
    {m : ℕ} (hm : m ≠ 0) {ζ : Ω} (hζ : IsPrimitiveRoot ζ m)
    {t : E} (ht : algebraMap E Ω t = ζ + ζ⁻¹) :
    finrank E E⟮ζ⟯ = 1 ∨ finrank E E⟮ζ⟯ = 2 := by
  let P : E[X] := C 1 * X ^ 2 + C (-t) * X + C 1
  have hdeg : P.natDegree = 2 := natDegree_quadratic one_ne_zero
  have hP : P ≠ 0 := by
    intro h
    simp [h] at hdeg
  have hroot : aeval ζ P = 0 := by
    simp [P, ht]
    field_simp [hζ.ne_zero hm]
    ring
  have hi : IsIntegral E ζ := (hζ.isIntegral (Nat.pos_of_ne_zero hm)).tower_top
  have hle := natDegree_le_of_dvd (minpoly.dvd E ζ hroot) hP
  have hpos := minpoly.natDegree_pos hi
  rw [IntermediateField.adjoin.finrank hi]
  omega

/-- A primitive root of order m in F forces φ(m) to divide [F : ℚ]. -/
theorem totient_dvd_degree {F : Type*} [Field F] [CharZero F]
    {m : ℕ} (hm : m ≠ 0) {ζ : F} (hζ : IsPrimitiveRoot ζ m) :
    m.totient ∣ finrank ℚ F := by
  let : NeZero m := ⟨hm⟩
  have hp := Nat.pos_of_ne_zero hm
  rw [← natDegree_cyclotomic m ℚ,
    hζ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hp)]
  exact minpoly.degree_dvd (hζ.isIntegral hp).tower_top

/-- If the trace of the cyclic inertia generator lies in E, then φ(m) divides 2g. -/
theorem totient_dvd_twice_degree {E Ω : Type*} [Field E] [NumberField E]
    [Field Ω] [Algebra E Ω] {m : ℕ} (hm : m ≠ 0) {ζ : Ω} (hζ : IsPrimitiveRoot ζ m)
    {t : E} (ht : algebraMap E Ω t = ζ + ζ⁻¹) :
    m.totient ∣ 2 * finrank ℚ E := by
  have hg : IsPrimitiveRoot (AdjoinSimple.gen E ζ) m := by
    apply IsPrimitiveRoot.of_map_of_injective (f := algebraMap E⟮ζ⟯ Ω) _ (algebraMap E⟮ζ⟯ Ω).injective
    rw [AdjoinSimple.algebraMap_gen]
    exact hζ
  have h := totient_dvd_degree hm hg
  rw [← finrank_mul_finrank ℚ E E⟮ζ⟯] at h
  rcases cyclotomic_relative_degree hm hζ ht with h1 | h2
  · rw [h1, mul_one] at h
    exact dvd_mul_of_dvd_right h 2
  · rwa [h2, mul_comm] at h

/-- Divisibility by the residue prime would force p−1 to divide 2g. -/
theorem prime_not_dvd_inertia {m p g : ℕ} (hp : p.Prime)
    (hd : m.totient ∣ 2 * g) (h : ¬ p - 1 ∣ 2 * g) : ¬ p ∣ m := by
  intro hpm
  apply h
  rw [← Nat.totient_prime hp]
  exact (Nat.totient_dvd_of_dvd hpm).trans hd

/-- In particular any prime greater than 2g+1 is excluded. -/
theorem large_prime_not_dvd_inertia {m p g : ℕ} (hp : p.Prime) (hg : 0 < g)
    (hd : m.totient ∣ 2 * g) (h : 2 * g + 1 < p) : ¬ p ∣ m := by
  apply prime_not_dvd_inertia hp hd
  intro h'
  have := Nat.le_of_dvd (by omega : 0 < 2 * g) h'
  omega

/-- The five possible inertia orders for E = ℚ. -/
theorem rational_orders {m : ℕ} (h : m.totient ∣ 2) :
    m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp at h
  have hle := Nat.le_of_dvd (by decide : 0 < 2) h
  by_cases h3 : 3 ∣ m
  · have ha := Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm))
      (Nat.totient_dvd_of_dvd h3)
    have hb : Nat.totient 3 = 2 := by decide
    have := Nat.eq_or_eq_of_totient_eq_totient h3 (by omega)
    omega
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (p := 2) hm (by
    intro p hp hpm
    have h1 := (Nat.totient_dvd_of_dvd hpm).trans h
    rw [Nat.totient_prime hp] at h1
    have h2 := Nat.le_of_dvd (by decide : 0 < 2) h1
    have hp2 := hp.two_le
    have hp3 : p ≠ 3 := fun e => h3 (e ▸ hpm)
    omega)
  have hk : m.primeFactorsList.length < 3 := by
    by_contra! hk
    have h8 : 8 ∣ m := hpow.symm ▸ pow_dvd_pow 2 hk
    have hbad := (Nat.totient_dvd_of_dvd h8).trans h
    exact (by decide : ¬ Nat.totient 8 ∣ 2) hbad
  generalize m.primeFactorsList.length = k at hk hpow
  interval_cases k <;> simp_all

theorem rational_order_dvd_twelve {m : ℕ} (h : m.totient ∣ 2) : m ∣ 12 := by
  rcases rational_orders h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem rational_trace_orders {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {m : ℕ}
    (hm : m ≠ 0) {ζ : Ω} (hζ : IsPrimitiveRoot ζ m)
    {t : ℚ} (ht : algebraMap ℚ Ω t = ζ + ζ⁻¹) :
    m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 := by
  apply rational_orders
  simpa using totient_dvd_twice_degree hm hζ ht

end NumberFieldES.GoodReduction

/-!
## Inertia, finite order characters and cyclic number fields

All finite extensions of K are represented as intermediate fields of a fixed
algebraic closure. The action on the cosets of the fixing subgroup accounts
for all embeddings, including for a non-Galois extension.
-/

set_option maxHeartbeats 1200000

namespace NumberFieldES.GoodReduction

open Module NumberField MulAction
open scoped Pointwise

section Orbits

variable {I C X : Type*} [Group I] [Group C] [MulAction I X]

/-- If all stabilizers act trivially through a quotient, every orbit has
size divisible by the order of the quotient. Sum over the orbits. -/
theorem quotient_dvd_card (ρ : I →* C) (hρ : Function.Surjective ρ)
    (h : ∀ x : X, stabilizer I x ≤ ρ.ker) :
    Nat.card C ∣ Nat.card X := by
  classical
  by_cases hx : Finite X
  · let _ := Fintype.ofFinite (orbitRel.Quotient I X)
    have hk : ρ.ker.index = Nat.card C := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ρ hρ).toEquiv
    rw [Nat.card_congr (selfEquivSigmaOrbits I X), Nat.card_sigma, ← hk]
    refine Finset.dvd_sum ?_
    intro w _
    rw [Nat.card_coe_set_eq, ← index_stabilizer]
    exact Subgroup.index_dvd_of_le (h _)
  · let _ : Infinite X := ⟨hx⟩
    simp

/-- An inertia element fixes the coset of an embedding precisely if its
conjugate lies in the fixing subgroup of the field. -/
theorem stabilizer_coset_iff {G : Type*} [Group G] {H I : Subgroup G}
    (a : G) (g : I) :
    g ∈ stabilizer I (a : G ⧸ H) ↔ a⁻¹ * (g : G) * a ∈ H := by
  change ((↑g * a : G) : G ⧸ H) = (a : G ⧸ H) ↔ _
  rw [eq_comm, QuotientGroup.eq, mul_assoc]

/-- On cosets of a normal subgroup the stabilizer condition reduces to the
single restriction of the character to inertia. -/
theorem fixes_normal_coset {G : Type*} [Group G] {H : Subgroup G} [hH : H.Normal]
    {I : Subgroup G} (x : G ⧸ H) (g : I) (hg : g ∈ stabilizer I x) :
    (g : G) ∈ H := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  have h := (stabilizer_coset_iff a g).mp hg
  simpa [mul_assoc] using hH.conj_mem _ h a

end Orbits

section Characters

/-- Every finite cyclic group has a faithful complex character. -/
theorem faithful_character (C : Type*) [Group C] [Finite C] [IsCyclic C] :
    ∃ ι : C →* ℂˣ, Function.Injective ι := by
  let n := Nat.card C
  let _ : NeZero n := ⟨Nat.card_pos.ne'⟩
  let e : C ≃* rootsOfUnity n ℂ := mulEquivOfCyclicCardEq (Complex.card_rootsOfUnity n).symm
  exact ⟨(rootsOfUnity n ℂ).subtype.comp e.toMonoidHom,
    Subtype.val_injective.comp e.injective⟩

/-- A character killed by n has cyclic image of order dividing n. -/
theorem character_image {G : Type*} [Group G] {n : ℕ} (hn : n ≠ 0)
    (ψ : G →* ℂˣ) (hψ : ∀ g, ψ g ^ n = 1) :
    IsCyclic ψ.range ∧ Nat.card ψ.range ∣ n := by
  let _ : NeZero n := ⟨hn⟩
  have hle : ψ.range ≤ rootsOfUnity n ℂ := by
    rintro _ ⟨g, rfl⟩
    exact (mem_rootsOfUnity ..).mpr (hψ g)
  exact ⟨Subgroup.isCyclic_of_le hle, (Complex.card_rootsOfUnity n) ▸
    Subgroup.card_dvd_of_le hle⟩

end Characters

variable (K : Type*) [Field K] [NumberField K]

abbrev Place := IsDedekindDomain.HeightOneSpectrum (𝓞 K)

variable {K}

/-- A choice of prime of the algebraic closure above a finite place. -/
abbrev PrimeAbove (v : Place K) :=
  {P : Ideal (𝓞 (AlgebraicClosure K)) // P.IsMaximal ∧ P.LiesOver v.asIdeal}

abbrev Decomp {v : Place K} (P : PrimeAbove v) := stabilizer (AbsGal K) P.val
abbrev Inertia {v : Place K} (P : PrimeAbove v) := P.val.inertia (AbsGal K)

def inertiaInclusion {v : Place K} (P : PrimeAbove v) : Inertia P →* Decomp P :=
  Subgroup.inclusion (Ideal.inertia_le_stabilizer P.val)

/-- Pass from a global finite-order character to a finite cyclic number field
using infinite Galois theory. Its Galois group is identified with the image. -/
theorem cyclic_field_of_character {n : ℕ} (hn : n ≠ 0) (ψ : AbsGal K →* ℂˣ)
    (hopen : IsOpen (ψ.ker : Set (AbsGal K))) (hψ : ∀ g, ψ g ^ n = 1) :
    ∃ L : Extension K, CyclicField L ∧ L.fixingSubgroup = ψ.ker ∧
      Nonempty (Gal(L/K) ≃* ψ.range) ∧ finrank K L ∣ n := by
  obtain ⟨hc, hd⟩ := character_image hn ψ hψ
  have hk : ψ.rangeRestrict.ker = ψ.ker := by
    ext g
    exact ⟨fun h => congrArg Subtype.val (show ψ.rangeRestrict g = 1 from h),
      fun h => Subtype.ext (show ψ g = 1 from h)⟩
  obtain ⟨L, hL, hf, he, hr⟩ := cyclic_field_of_quotient ψ.rangeRestrict
    (by rwa [hk]) ψ.rangeRestrict_surjective
  exact ⟨L, hL, hf.trans hk, he, hr ▸ hd⟩

end NumberFieldES.GoodReduction

namespace NumberFieldES.GoodReduction

open Module NumberField MulAction
open scoped Pointwise

universe u w

variable {K : Type u} [Field K] [NumberField K]

/-- The exponent permitted by the Grunwald–Wang theorem.
The exceptional case is possible only when 8 divides n. -/
def wangExponent (n : ℕ) : ℕ := if 8 ∣ n then 2 * n else n

/-- Arithmetic input. For a finite set of places, prescribe arbitrary local
finite-order characters with open kernel of exponent dividing n. The global
character may have twice that exponent in the exceptional case. -/
def GrunwaldWang (K : Type u) [Field K] [NumberField K] : Prop :=
  ∀ (P : ∀ v : Place K, PrimeAbove v) (S : Finset (Place K)) (n : ℕ), n ≠ 0 →
    ∀ χ : ∀ v : Place K, Decomp (P v) →* ℂˣ,
      (∀ v ∈ S, IsOpen ((χ v).ker : Set (Decomp (P v))) ∧ ∀ g, χ v g ^ n = 1) →
      ∃ ψ : AbsGal K →* ℂˣ, IsOpen (ψ.ker : Set (AbsGal K)) ∧
        (∀ g, ψ g ^ wangExponent n = 1) ∧
        ∀ v ∈ S, ∀ g : Decomp (P v), ψ g.val = χ v g

/-- A local quotient on the decomposition group which extends the given
inertia action. The quotient is totally ramified when ρ is surjective. -/
def ExtendsInertia {v : Place K} (P : PrimeAbove v) {Γ : Type w} [Group Γ]
    (ρ : Inertia P →* Γ) : Prop :=
  ∃ r : Decomp P →* Γ, IsOpen (r.ker : Set (Decomp P)) ∧
    ∀ g, r (inertiaInclusion P g) = ρ g

omit [NumberField K] in
/-- Bridge from a splitting on the quotient by the inertia kernel.
The map q is the natural map from the decomposition group to that quotient. -/
theorem extends_of_retraction {v : Place K} {P : PrimeAbove v} {Γ : Type w} [Group Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] (ρ : Inertia P →* Γ)
    {G : Type*} [Group G] [TopologicalSpace G]
    (q : Decomp P →* G) (hq : Continuous q) (i : Γ →* G)
    (hqi : ∀ g, q (inertiaInclusion P g) = i (ρ g))
    (r : G →* Γ) (hr : Continuous r) (hri : Function.LeftInverse r i) :
    ExtendsInertia P ρ := by
  refine ⟨r.comp q, (isOpen_discrete ({1} : Set Γ)).preimage (hr.comp hq), ?_⟩
  intro g
  rw [MonoidHom.comp_apply, hqi, hri (ρ g)]

omit [NumberField K] in
/-- The local quotient has degree equal to the order of the inertia image,
and its restriction to inertia has precisely the original kernel. -/
theorem local_degree {v : Place K} {P : PrimeAbove v} {Γ : Type w} [Group Γ]
    {ρ : Inertia P →* Γ} (hρ : Function.Surjective ρ) (h : ExtendsInertia P ρ) :
    ∃ r : Decomp P →* Γ, IsOpen (r.ker : Set (Decomp P)) ∧
      r.ker.index = Nat.card Γ ∧ Nonempty ((Decomp P ⧸ r.ker) ≃* Γ) ∧
      r.ker.comap (inertiaInclusion P) = ρ.ker := by
  obtain ⟨r, hr, he⟩ := h
  have hs : Function.Surjective r := by
    intro y
    obtain ⟨g, rfl⟩ := hρ y
    exact ⟨_, he g⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective r hs
  refine ⟨r, hr, ?_, ⟨e⟩, ?_⟩
  · rw [Subgroup.index_eq_card]
    exact Nat.card_congr e.toEquiv
  · ext g
    rw [Subgroup.mem_comap, MonoidHom.mem_ker, he, MonoidHom.mem_ker]

omit [NumberField K] in
/-- Use a faithful character to preserve exactly the kernel on inertia. -/
theorem local_character {v : Place K} {P : PrimeAbove v} {Γ : Type w}
    [Group Γ] [Finite Γ] [IsCyclic Γ] {ρ : Inertia P →* Γ}
    (h : ExtendsInertia P ρ) :
    ∃ χ : Decomp P →* ℂˣ, IsOpen (χ.ker : Set (Decomp P)) ∧
      (∀ g, χ g ^ Nat.card Γ = 1) ∧
      ∃ r : Decomp P →* Γ, (∀ g, r (inertiaInclusion P g) = ρ g) ∧
        χ.ker = r.ker := by
  obtain ⟨r, hr, he⟩ := h
  obtain ⟨ι, hi⟩ := faithful_character Γ
  have heq (g : Decomp P) : (ι.comp r) g = 1 ↔ r g = 1 := by
    rw [MonoidHom.comp_apply, ← map_one ι, hi.eq_iff]
  refine ⟨ι.comp r, ?_, ?_, r, he, Subgroup.ext heq⟩
  · have hk : (ι.comp r).ker = r.ker := Subgroup.ext heq
    rwa [hk]
  · intro g
    rw [MonoidHom.comp_apply, ← map_pow, pow_card_eq_one', map_one]

/-- The local data can arise from different primes ℓ at different places.
Each Γ is the image of the inertia action. -/
structure InertiaData (K : Type u) [Field K] [NumberField K] where
  prime : ∀ v : Place K, PrimeAbove v
  image : Place K → Type w
  [group : ∀ v, Group (image v)]
  [finite : ∀ v, Finite (image v)]
  action : ∀ v, Inertia (prime v) →* image v
  onto : ∀ v, Function.Surjective (action v)
  bad : Finset (Place K)
  mem_bad : ∀ v, v ∈ bad ↔ ∃ g, action v g ≠ 1

attribute [instance] InertiaData.group InertiaData.finite

namespace InertiaData

variable (A : InertiaData K)

def order (v : Place K) : ℕ := Nat.card (A.image v)

def M₀ : ℕ := A.bad.lcm A.order

theorem order_pos (v : Place K) : 0 < A.order v := Nat.card_pos

theorem M₀_ne_zero : A.M₀ ≠ 0 :=
  Finset.lcm_ne_zero_iff.mpr fun v _ => (A.order_pos v).ne'

theorem M₀_empty (h : A.bad = ∅) : A.M₀ = 1 := by simp [M₀, h]

/-- Unramified at every prime of L. The cosets of Gal(Ω/L) correspond to
K-embeddings of L into Ω, so every prime over the chosen v is tested. -/
def UnramifiedAfter (L : Extension K) : Prop :=
  ∀ (v : Place K) (x : AbsGal K ⧸ L.fixingSubgroup),
    stabilizer (Inertia (A.prime v)) x ≤ (A.action v).ker

/-- The inertia condition in terms of all conjugates of the fixing subgroup. -/
theorem unramified_iff_conjugates (L : Extension K) :
    A.UnramifiedAfter L ↔
      ∀ v (a : AbsGal K) (g : Inertia (A.prime v)),
        a⁻¹ * (g : AbsGal K) * a ∈ L.fixingSubgroup → A.action v g = 1 := by
  constructor
  · intro hu v a g hg
    exact hu v a ((stabilizer_coset_iff a g).mpr hg)
  · intro hu v x g hg
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    exact hu v a g ((stabilizer_coset_iff a g).mp hg)

/-- The Néron–Ogg–Shafarevich input for the given variety. -/
def ReductionCriterion (Good : Extension K → Prop) : Prop :=
  ∀ L : Extension K, FiniteDimensional K L → (Good L ↔ A.UnramifiedAfter L)

/-- Group-theoretic lower bound. No Galois or cyclic hypothesis on L. -/
theorem M₀_dvd_degree {L : Extension K} (h : A.UnramifiedAfter L) :
    A.M₀ ∣ finrank K L := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, Subgroup.index_eq_card]
  exact Finset.lcm_dvd fun v _ => quotient_dvd_card _ (A.onto v) (h v)

end InertiaData

end NumberFieldES.GoodReduction

namespace NumberFieldES.GoodReduction

open Module NumberField MulAction
open scoped Pointwise

variable {K : Type*} [Field K] [NumberField K]

/-- Only one excess factor of two is possible. -/
theorem degree_cases {m n : ℕ} (hm : m ≠ 0) (h₁ : m ∣ n) (h₂ : n ∣ wangExponent m) :
    n = m ∨ (8 ∣ m ∧ n = 2 * m) := by
  unfold wangExponent at h₂
  split at h₂
  · rename_i h8
    obtain ⟨d, rfl⟩ := h₁
    rw [mul_comm 2 m] at h₂
    have hd := Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hm) h₂
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with rfl | rfl
    · exact Or.inl (mul_one _)
    · exact Or.inr ⟨h8, mul_comm _ _⟩
  · exact Or.inl (Nat.dvd_antisymm h₂ h₁)

/-- The degrees of all finite extensions giving good reduction. -/
def GoodDegrees (Good : Extension K → Prop) : Set ℕ :=
  {n | ∃ L : Extension K, FiniteDimensional K L ∧ Good L ∧ finrank K L = n}

namespace InertiaData

variable (A : InertiaData K)

/-- The two local conclusions needed at the bad places. -/
def LocalInput : Prop :=
  ∀ v ∈ A.bad, IsCyclic (A.image v) ∧ ExtendsInertia (A.prime v) (A.action v)

/-- Exact local realization in a global extension, expressed on the
decomposition group. Its quotient has degree mᵥ and is identified with Γᵥ. -/
def RealizesAt (L : Extension K) (v : Place K) : Prop :=
  ∃ r : Decomp (A.prime v) →* A.image v,
    (∀ g, r (inertiaInclusion (A.prime v) g) = A.action v g) ∧
    L.fixingSubgroup.subgroupOf (Decomp (A.prime v)) = r.ker ∧
    r.ker.index = A.order v ∧
    Nonempty ((Decomp (A.prime v) ⧸ r.ker) ≃* A.image v)

/-- Local realization at bad places implies unramifiedness everywhere.
At a good place this follows directly from the definition of the bad set. -/
theorem unramified_of_realizes {L : Extension K} (hgal : IsGalois K L)
    (hreal : ∀ v ∈ A.bad, A.RealizesAt L v) : A.UnramifiedAfter L := by
  intro v x g hg
  by_cases hv : v ∈ A.bad
  · obtain ⟨r, hr, hk, _⟩ := hreal v hv
    have hmem := fixes_normal_coset x g hg
    rw [MonoidHom.mem_ker, ← hr, ← MonoidHom.mem_ker, ← hk, Subgroup.mem_subgroupOf]
    exact hmem
  · by_contra h
    exact hv ((A.mem_bad v).mpr ⟨g, h⟩)

/-- Build a cyclic extension by applying Grunwald–Wang to faithful characters
of the local cyclic quotients. The global degree divides the character exponent. -/
theorem global_realization (gw : GrunwaldWang K) (hloc : A.LocalInput) :
    ∃ L : Extension K, CyclicField L ∧
      (∀ v ∈ A.bad, A.RealizesAt L v) ∧ finrank K L ∣ wangExponent A.M₀ := by
  classical
  have choices (v : Place K) :
      ∃ χ : Decomp (A.prime v) →* ℂˣ, v ∈ A.bad →
        IsOpen (χ.ker : Set (Decomp (A.prime v))) ∧
        (∀ g, χ g ^ A.order v = 1) ∧
        ∃ r : Decomp (A.prime v) →* A.image v,
          (∀ g, r (inertiaInclusion (A.prime v) g) = A.action v g) ∧ χ.ker = r.ker := by
    by_cases hv : v ∈ A.bad
    · obtain ⟨hc, hl⟩ := hloc v hv
      obtain ⟨χ, hχ⟩ := local_character hl
      exact ⟨χ, fun _ => hχ⟩
    · exact ⟨1, fun h => absurd h hv⟩
  choose χ hχ using choices
  have killed (v : Place K) (hv : v ∈ A.bad) (g : Decomp (A.prime v)) :
      χ v g ^ A.M₀ = 1 := by
    obtain ⟨d, hd⟩ : A.order v ∣ A.M₀ := Finset.dvd_lcm hv
    rw [hd, pow_mul, (hχ v hv).2.1 g, one_pow]
  obtain ⟨ψ, hopen, hp, he⟩ := gw A.prime A.bad A.M₀ A.M₀_ne_zero χ
    (fun v hv => ⟨(hχ v hv).1, killed v hv⟩)
  have hn : wangExponent A.M₀ ≠ 0 := by
    unfold wangExponent
    split <;> simp [A.M₀_ne_zero]
  obtain ⟨L, hL, hfix, _, hd⟩ := cyclic_field_of_character hn ψ hopen hp
  refine ⟨L, hL, ?_, hd⟩
  intro v hv
  obtain ⟨r, hr, hk⟩ := (hχ v hv).2.2
  have hs : Function.Surjective r := by
    intro y
    obtain ⟨g, rfl⟩ := A.onto v y
    exact ⟨_, hr g⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective r hs
  refine ⟨r, hr, ?_, ?_, ⟨e⟩⟩
  · rw [hfix, ← hk]
    ext g
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, he v hv, MonoidHom.mem_ker]
  · rw [Subgroup.index_eq_card]
    exact Nat.card_congr e.toEquiv

/-- Corollary 5 at the level of inertia representations. -/
theorem unramified_extension (gw : GrunwaldWang K) (hloc : A.LocalInput) :
    ∃ L : Extension K, CyclicField L ∧ A.UnramifiedAfter L ∧
      (finrank K L = A.M₀ ∨ (8 ∣ A.M₀ ∧ finrank K L = 2 * A.M₀)) := by
  obtain ⟨L, hL, hreal, hd⟩ := A.global_realization gw hloc
  have hu := A.unramified_of_realizes hL.2.1 hreal
  exact ⟨L, hL, hu, degree_cases A.M₀_ne_zero (A.M₀_dvd_degree hu) hd⟩

/-- The minimality statement needs only the reduction criterion and the
inertia action. In particular, the competing field need not be Galois. -/
theorem divides_good_degrees {Good : Extension K → Prop} (hnos : A.ReductionCriterion Good)
    {n : ℕ} (h : n ∈ GoodDegrees Good) : A.M₀ ∣ n := by
  obtain ⟨L, hL, hgood, rfl⟩ := h
  exact A.M₀_dvd_degree ((hnos L hL).mp hgood)

/-- Corollary 5, including the possible exceptional factor and minimality
among all finite extensions when the exceptional case is excluded. -/
theorem corollary5 (gw : GrunwaldWang K) (hloc : A.LocalInput)
    {Good : Extension K → Prop} (hnos : A.ReductionCriterion Good) :
    (∀ n ∈ GoodDegrees Good, A.M₀ ∣ n) ∧
    (∃ L : Extension K, CyclicField L ∧ Good L ∧
      (finrank K L = A.M₀ ∨ (8 ∣ A.M₀ ∧ finrank K L = 2 * A.M₀))) ∧
    (¬ 8 ∣ A.M₀ → IsLeast (GoodDegrees Good) A.M₀ ∧
      ∃ L : Extension K, CyclicField L ∧ Good L ∧ finrank K L = A.M₀) := by
  obtain ⟨L, hL, hu, hd⟩ := A.unramified_extension gw hloc
  have hg := (hnos L hL.1).mpr hu
  refine ⟨fun _ => A.divides_good_degrees hnos, ⟨L, hL, hg, hd⟩, ?_⟩
  intro h8
  have he := hd.resolve_right (fun h => h8 h.1)
  refine ⟨⟨⟨L, hL.1, hg, he⟩, ?_⟩, L, hL, hg, he⟩
  intro n hn
  have hdvd := A.divides_good_degrees hnos hn
  obtain ⟨F, hF, _, rfl⟩ := hn
  exact Nat.le_of_dvd Module.finrank_pos hdvd

/-- The empty bad set needs no character extension theorem. -/
theorem no_bad_places (h : A.bad = ∅) {Good : Extension K → Prop}
    (hnos : A.ReductionCriterion Good) :
    A.M₀ = 1 ∧ Good (⊥ : Extension K) := by
  refine ⟨A.M₀_empty h, (hnos ⊥ inferInstance).mpr ?_⟩
  intro v _ g _
  by_contra hg
  have hv := (A.mem_bad v).mpr ⟨g, hg⟩
  simp [h] at hv

/-- For a rational centre the root of unity may live in a different
coefficient field at each place. -/
def RationalTraces (Ω : Place K → Type*) [∀ v, Field (Ω v)] [∀ v, Algebra ℚ (Ω v)] : Prop :=
  ∀ v ∈ A.bad, ∃ (ζ : Ω v) (t : ℚ),
    IsPrimitiveRoot ζ (A.order v) ∧ algebraMap ℚ (Ω v) t = ζ + ζ⁻¹

theorem M₀_dvd_twelve {Ω : Place K → Type*} [∀ v, Field (Ω v)] [∀ v, Algebra ℚ (Ω v)]
    (ht : A.RationalTraces Ω) : A.M₀ ∣ 12 := by
  apply Finset.lcm_dvd
  intro v hv
  obtain ⟨ζ, t, hζ, ht⟩ := ht v hv
  apply rational_order_dvd_twelve
  simpa using totient_dvd_twice_degree (A.order_pos v).ne' hζ ht

/-- Corollary 5 for E = ℚ. The least degree divides twelve and is realized
by a cyclic extension. -/
theorem corollary5_rational (gw : GrunwaldWang K) (hloc : A.LocalInput)
    {Good : Extension K → Prop} (hnos : A.ReductionCriterion Good)
    {Ω : Place K → Type*} [∀ v, Field (Ω v)] [∀ v, Algebra ℚ (Ω v)]
    (ht : A.RationalTraces Ω) :
    A.M₀ ∣ 12 ∧ IsLeast (GoodDegrees Good) A.M₀ ∧
      ∃ L : Extension K, CyclicField L ∧ Good L ∧ finrank K L = A.M₀ := by
  have h12 := A.M₀_dvd_twelve ht
  have h8 : ¬ 8 ∣ A.M₀ := fun h => (by decide : ¬ 8 ∣ 12) (h.trans h12)
  exact ⟨h12, (A.corollary5 gw hloc hnos).2.2 h8⟩

end InertiaData

end NumberFieldES.GoodReduction

#print axioms NumberFieldES.GoodReduction.InertiaData.M₀_dvd_degree
#print axioms NumberFieldES.GoodReduction.InertiaData.global_realization
#print axioms NumberFieldES.GoodReduction.InertiaData.corollary5
#print axioms NumberFieldES.GoodReduction.InertiaData.corollary5_rational
#print axioms NumberFieldES.GoodReduction.totient_dvd_twice_degree
#print axioms NumberFieldES.GoodReduction.large_prime_not_dvd_inertia
#print axioms NumberFieldES.GoodReduction.rational_trace_orders
#print axioms NumberFieldES.GoodReduction.cyclic_field_of_character
#print axioms NumberFieldES.GoodReduction.extends_of_retraction
#print axioms NumberFieldES.GoodReduction.local_degree
