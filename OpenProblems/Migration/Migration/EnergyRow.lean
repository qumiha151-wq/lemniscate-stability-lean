import Migration.EnergySum

/-! The central coefficient of the square of a self-conjugate row
is its full energy. -/

noncomputable section
open scoped ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Laurent.EnergyDigit
set_option maxHeartbeats 1200000
abbrev Index := ℤ×ℤ

def mirror (a : Index) : Index := (a.1,-a.2)
def SelfConj (p : Series) : Prop := ∀ a, p (mirror a) = conj (p a)
def IntegerRows (p : Series) : Prop :=
  ∀ a, ∃ x y : ℤ, (p a).re = x ∧ (p a).im = y

def part (p : Series) (j : ℤ) (a : Index) : ℂ := if a.1=j then p a else 0
def exponent (n : ℕ) (a : Index) : ℕ := (a.2+n).toNat
def degree (n : ℕ) (u : Index×Index) := exponent n u.1+exponent n u.2
def lane (p : Series) (j : ℤ) (u : Index×Index) : ℤ :=
  ⌊(part p j u.1 * part p j u.2).re⌋

def rowEnergy (p : Series) (j : ℤ) : ℝ :=
  ∑ a ∈ p.support, ‖part p j a‖^2

def pack (p : Series) (j : ℤ) (n w : ℕ) : ℂ :=
  ∑ a ∈ p.support, part p j a * (↑(((2:ℝ)^w) ^ (exponent n a)) : ℂ)

def pairs (p : Series) := p.support ×ˢ p.support

theorem lane_cast {p : Series} (h : IntegerRows p) (j : ℤ) (a b : Index) :
    (lane p j (a,b):ℝ) = (part p j a * part p j b).re := by
  obtain ⟨x,y,hx,hy⟩ := h a
  obtain ⟨z,t,hz,ht⟩ := h b
  unfold lane
  by_cases e : a.1=j <;> by_cases f : b.1=j <;> simp [part,e,f]
  rw [hx,hy,hz,ht,←Int.cast_mul,←Int.cast_mul,←Int.cast_sub,Int.floor_intCast]

theorem lane_abs {p : Series} (h : IntegerRows p) (j : ℤ) :
    (∑ u ∈ pairs p, |(lane p j u:ℝ)|) ≤ (mass p)^2 := by
  have b (a : Index) : ‖part p j a‖ ≤ ‖p a‖ := by
    unfold part
    split
    · exact le_rfl
    · simp
  rw [pairs,Finset.sum_product,mass,Finsupp.sum,sq,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  rw [lane_cast h]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  exact mul_le_mul (b a) (b c) (norm_nonneg _) (norm_nonneg _)

theorem mirror_mem {p : Series} (h : SelfConj p) {a : Index} (ha : a∈p.support) :
    mirror a ∈ p.support := by
  rw [Finsupp.mem_support_iff,h]
  intro e
  apply Finsupp.mem_support_iff.mp ha
  simpa using congrArg (starRingEnd ℂ) e

theorem center_eq {p : Series} {n : ℕ} {J : ℤ} (box : Box J n p)
    (h : IntegerRows p) (sym : SelfConj p) (j : ℤ) :
    (center (pairs p) (degree n) (lane p j) (2*n):ℝ) = rowEnergy p j := by
  rw [center_cast,pairs,Finset.sum_product,rowEnergy]
  apply Finset.sum_congr rfl
  intro a ha
  have ba := abs_le.mp (box a ha).2
  rw [Finset.sum_eq_single_of_mem (mirror a) (mirror_mem sym ha)]
  · have target : degree n (a,mirror a) = 2*n := by
      simp only [degree,exponent,mirror]
      omega
    rw [if_pos target,lane_cast h]
    by_cases e : a.1=j
    · have eq : (mirror a).1=j := e
      rw [part,if_pos e,part,if_pos eq,sym,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
    · have eq : (mirror a).1≠j := e
      simp [part,e,eq]
  · intro b hb ne
    rw [lane_cast h]
    have bb := abs_le.mp (box b hb).2
    by_cases e : degree n (a,b) = 2*n
    · have s : b.2 = -a.2 := by
        simp only [degree,exponent] at e
        omega
      by_cases x : a.1=j
      · have y : b.1≠j := fun z => ne (Prod.ext (z.trans x.symm) s)
        simp [part,y]
      · simp [part,x]
    · exact if_neg e

theorem pack_sq {p : Series} (h : IntegerRows p) (j : ℤ) (n w : ℕ) :
    (pack p j n w ^ 2).re =
       ∑ u ∈ pairs p, (lane p j u:ℝ)*(2^w)^(degree n u) := by
  rw [sq,pack,Finset.sum_mul_sum,Complex.re_sum,pairs,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [lane_cast h,degree,pow_add]
  simp only [mul_mul_mul_comm (part p j a) _ (part p j b),←Complex.ofReal_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem read_energy {p : Series} {n w : ℕ} {J : ℤ} (box : Box J n p)
    (h : IntegerRows p) (sym : SelfConj p) (j : ℤ) {r : ℤ}
    (val : (r:ℝ)=(pack p j n w ^ 2).re) (cap : 2*(mass p)^2<2^w) :
    (read w (2*n) r : ℝ) = rowEnergy p j := by
  have hc := center_eq box h sym j
  have hc0 : (0:ℝ)≤center (pairs p) (degree n) (lane p j) (2*n) := by
    rw [hc,rowEnergy]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have he := read_sum _ _ _ _ _ _ (val.trans (pack_sq h j n w)) hc0
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (lane_abs h j) (by norm_num : (0:ℝ)≤2)) cap)
  rw [he,hc]

end MigrationGeometry.RestartDuhamel.Laurent.EnergyDigit
#print axioms MigrationGeometry.RestartDuhamel.Laurent.EnergyDigit.read_energy
