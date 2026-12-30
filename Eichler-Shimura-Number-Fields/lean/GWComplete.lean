import GWTwo

/-!
Grunwald–Wang for residue-ring valued cocycles. The odd prime-power
case uses cyclicity of the unit group. The twisting coefficient is
increased to two exactly when the modulus is divisible by eight.
-/
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace GW
variable {G : Type*} [Group G]

theorem odd_part (p : ℕ) (hp : p.Prime) (hne : p ≠ 2) (a : ℕ)
    (χ : G →* (ZMod (p^a))ˣ) (b : G → ZMod (p^a))
    (hc : ∀ g h, b (g*h) = b g + (χ g).val * b h)
    (hl : ∀ g, ∃ i, b g = i - (χ g).val * i) :
    ∃ i, ∀ g, (if 8 ∣ p^a then 2 else 1 : ZMod (p^a)) * b g =
      (if 8 ∣ p^a then 2 else 1 : ZMod (p^a)) * (i - (χ g).val * i) := by
  let _ : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have : IsCyclic (ZMod (p^a))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hne a
  obtain ⟨i, hi⟩ := cyclic (p^a) χ b hc hl
  have h8 : ¬ 8 ∣ p^a := fun d =>
    (hp.odd_of_ne_two hne).pow.not_two_dvd_nat ((by decide : 2 ∣ 8).trans d)
  exact ⟨i, by simpa [h8] using hi⟩

/-- A solution on a prime power persists when the correction factor
is enlarged from one to two. -/
theorem scale_up {m N : ℕ} (hd : m ∣ N) (χ : G →* (ZMod m)ˣ)
    (b : G → ZMod m) (i : ZMod m)
    (h : ∀ g, (if 8 ∣ m then 2 else 1 : ZMod m) * b g =
      (if 8 ∣ m then 2 else 1 : ZMod m) * (i - (χ g).val * i)) :
    ∃ j, ∀ g, (if 8 ∣ N then 2 else 1 : ZMod m) * b g =
      (if 8 ∣ N then 2 else 1 : ZMod m) * (j - (χ g).val * j) := by
  by_cases h8 : 8 ∣ m
  · exact ⟨i, by simpa [h8, h8.trans hd] using h⟩
  have hi : ∀ g, b g = i - (χ g).val * i := by simpa [h8] using h
  exact ⟨i, fun g => by rw [hi g]⟩

/-- Project to each maximal prime-power factor. The CRT equivalence also
handles modulus one, for which the family of components is empty. -/
theorem assemble (N : ℕ) [NeZero N]
    (χ : G →* (ZMod N)ˣ) (b : G → ZMod N)
    (hc : ∀ g h, b (g*h) = b g + (χ g).val * b h)
    (hl : ∀ g, ∃ i, b g = i - (χ g).val * i)
    (hpart : ∀ (p : ℕ) (_ : p.Prime) (a : ℕ) (χ' : G →* (ZMod (p^a))ˣ)
      (b' : G → ZMod (p^a)),
      (∀ g h, b' (g*h) = b' g + (χ' g).val * b' h) →
      (∀ g, ∃ i, b' g = i - (χ' g).val * i) →
      ∃ i, ∀ g, (if 8 ∣ p^a then 2 else 1 : ZMod (p^a)) * b' g =
        (if 8 ∣ p^a then 2 else 1 : ZMod (p^a)) * (i - (χ' g).val * i)) :
    ∃ i, ∀ g, (if 8 ∣ N then 2 else 1 : ZMod N) * b g =
      (if 8 ∣ N then 2 else 1 : ZMod N) * (i - (χ g).val * i) := by
  let e := ZMod.equivPi N (NeZero.ne N)
  let m (p : N.primeFactors) := p.val ^ N.factorization p.val
  let pr (p : N.primeFactors) : ZMod N →+* ZMod (m p) :=
    (Pi.evalRingHom (fun p => ZMod (m p)) p).comp e.toRingHom
  have each (p : N.primeFactors) :
      ∃ j : ZMod (m p), ∀ g, (if 8 ∣ N then 2 else 1 : ZMod (m p)) * pr p (b g) =
        (if 8 ∣ N then 2 else 1 : ZMod (m p)) * (j - pr p (χ g).val * j) := by
    let χ' : G →* (ZMod (m p))ˣ := (Units.map (pr p).toMonoidHom).comp χ
    let b' : G → ZMod (m p) := fun g => pr p (b g)
    have hc' (g h) : b' (g*h) = b' g + (χ' g).val * b' h := by
      change pr p (b (g*h)) = pr p (b g) + pr p (χ g).val * pr p (b h)
      rw [hc g h, map_add, map_mul]
    have hl' (g) : ∃ i, b' g = i - (χ' g).val * i := by
      obtain ⟨i, hi⟩ := hl g
      refine ⟨pr p i, ?_⟩
      change pr p (b g) = pr p i - pr p (χ g).val * pr p i
      rw [hi, map_sub, map_mul]
    obtain ⟨i, hi⟩ := hpart p.val (Nat.prime_of_mem_primeFactors p.property)
      (N.factorization p.val) χ' b' hc' hl'
    exact scale_up (Nat.ordProj_dvd N p.val) χ' b' i hi
  choose j hj using each
  refine ⟨e.symm j, fun g => ?_⟩
  apply e.injective
  funext p
  change pr p ((if 8 ∣ N then 2 else 1 : ZMod N) * b g) =
    pr p ((if 8 ∣ N then 2 else 1 : ZMod N) * (e.symm j - (χ g).val * e.symm j))
  have he : pr p (e.symm j) = j p := congrFun (e.apply_symm_apply j) p
  rw [map_mul, map_mul, map_sub, map_mul, he]
  by_cases h8 : 8 ∣ N
  · simpa only [ite_eq_left h8, map_ofNat] using hj p g
  · simpa only [ite_eq_right h8, map_one] using hj p g

/-- Suppose each affine transformation x ↦ b g + χ g * x has a fixed point.
There is a common fixed point modulo N when 8 ∤ N, and modulo N/2 in general. -/
theorem local_to_global (N : ℕ) [NeZero N]
    (χ : G →* (ZMod N)ˣ) (b : G → ZMod N)
    (hc : ∀ g h, b (g*h) = b g + (χ g).val * b h)
    (hl : ∀ g, ∃ i, b g = i - (χ g).val * i) :
    ∃ i, ∀ g, (if 8 ∣ N then 2 else 1 : ZMod N) * b g =
      (if 8 ∣ N then 2 else 1 : ZMod N) * (i - (χ g).val * i) := by
  apply assemble N χ b hc hl
  intro p hp a χ' b' hc' hl'
  by_cases h : p = 2
  · subst p
    exact two_part_strong a χ' b' hc' hl'
  · exact odd_part p hp h a χ' b' hc' hl'

end GW
#print axioms GW.local_to_global
