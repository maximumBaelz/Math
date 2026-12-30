import CommutingBase

/-! Reindexing the two lower triangular branches of the Hecke action. -/
set_option autoImplicit false
noncomputable section
open UpperHalfPlane
namespace Fill.Lift.PreSpace

private theorem residues {p q : ℕ} (hq : 0 < q) (h : Nat.Coprime p q)
    (f g : ℕ → ℂ) (e : ∀ b, f b = g (p*b % q)) :
    ∑ b ∈ Finset.range q, f b = ∑ b ∈ Finset.range q, g b := by
  let i := fun b : ℕ => p*b % q
  have hm : Set.MapsTo i (Finset.range q) (Finset.range q) :=
    fun b _ => Finset.mem_range.mpr (Nat.mod_lt _ hq)
  have hi : Set.InjOn i (Finset.range q) := by
    intro a ha b hb hab
    have he : p*a ≡ p*b [MOD q] := hab
    exact (he.cancel_left_of_coprime h.symm).eq_of_lt_of_lt
      (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
  exact Finset.sum_nbij i (fun _ hb => hm hb) hi
    (Finset.surjOn_of_injOn_of_card_le i hm hi le_rfl) (fun b _ => e b)

private theorem digits {p q : ℕ} (hp : 0 < p) (f : ℕ → ℕ → ℂ) (g : ℕ → ℂ)
    (e : ∀ b c, f b c = g (b+p*c)) :
    (∑ b ∈ Finset.range p, ∑ c ∈ Finset.range q, f b c) =
      ∑ k ∈ Finset.range (p*q), g k := by
  rw [← Finset.sum_product _ _ (fun bc : ℕ × ℕ => f bc.1 bc.2)]
  refine Finset.sum_bij' (fun bc _ => bc.1 + p*bc.2) (fun k _ => (k%p,k/p))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨b,c⟩ h
    obtain ⟨hb,hc⟩ := Finset.mem_product.mp h
    apply Finset.mem_range.mpr
    calc
      b + p*c < p + p*c := Nat.add_lt_add_right (Finset.mem_range.mp hb) _
      _ = p*(c+1) := by ring
      _ ≤ p*q := Nat.mul_le_mul_left _ (Finset.mem_range.mp hc)
  · intro k hk
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp),
      Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr
        (by rw [Nat.mul_comm]; exact Finset.mem_range.mp hk))⟩
  · rintro ⟨b,c⟩ h
    have hb := Finset.mem_range.mp (Finset.mem_product.mp h).1
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb,
      Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hb, zero_add]
  · intro k _
    exact Nat.mod_add_div k p
  · intro bc _
    exact e _ _

def down {q : ℕ} (hq : 0 < q) (z : ℍ) (b : ℕ) : ℍ :=
  ⟨((z:ℂ)+b)/q, by
    rw [← Complex.ofReal_natCast q, Complex.div_ofReal_im]
    rw [Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos z.im_pos (show (0:ℝ) < q by positivity)⟩

theorem upper_lower {p q : ℕ} (hpos : 0 < p) (hq : 0 < q) (h : Nat.Coprime p q)
    (f : Form) (hf : ∀ (z : ℍ) (n : ℕ), f ((z:ℂ)+n) = f z) (z : ℍ) :
    (∑ b ∈ Finset.range q, f (p * (((z:ℂ)+b)/q))) =
      ∑ b ∈ Finset.range q, f ((p*(z:ℂ)+b)/q) := by
  refine residues hq h _ _ (fun b => ?_)
  have hq' : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let w := down hq (dilate hpos z) (p*b % q)
  have e : p * (((z:ℂ)+b)/q) = (w:ℂ)+((p*b/q:ℕ):ℂ) := by
    change _ = ((p*(z:ℂ)+((p*b%q:ℕ):ℂ))/q) + _
    have hd : ((p*b%q:ℕ):ℂ)+(q:ℂ)*((p*b/q:ℕ):ℂ) = (p:ℂ)*b := by
      exact_mod_cast Nat.mod_add_div (p*b) q
    field_simp
    linear_combination -hd
  rw [e,hf w]
  rfl

theorem lower_lower {p q : ℕ} (hp : 0 < p) (f : Form) (z : ℍ) :
    (∑ b ∈ Finset.range p, ∑ c ∈ Finset.range q, f (((((z:ℂ)+b)/p)+c)/q)) =
      ∑ k ∈ Finset.range (p*q), f (((z:ℂ)+k)/↑(p*q)) := by
  refine digits hp _ _ (fun b c => ?_)
  have hp' : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  push_cast
  rw [div_add' _ _ _ hp']
  congr 1
  simp only [div_eq_mul_inv, mul_inv]
  ring

end Fill.Lift.PreSpace
