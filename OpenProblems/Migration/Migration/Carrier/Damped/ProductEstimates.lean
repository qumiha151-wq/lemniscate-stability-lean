import Migration.Carrier.Damped.PrincipalMultiplier

/-! # A one-derivative gain for all terms involving derivatives of a multiplier -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Damped

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t r H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {f g u v : Wiener.Field a b}

variable {c w z : Wiener.Field a b} {l : a ≤ b}
  {A B D : ℝ}
variable (p : Classical 4 u) (q₀ : Classical 4 v)

theorem Classical.add (p : Classical 4 u) (q : Classical 4 v) : Classical 4 (u+v) :=
  fun t => (p t).add (q t)
theorem Classical.sub (p : Classical 4 u) (q : Classical 4 v) : Classical 4 (u-v) :=
  fun t => (p t).sub (q t)
theorem Classical.mul (p : Classical 4 u) (q : Classical 4 v) : Classical 4 (u*v) :=
  fun t => (p t).mul (q t)

def term (i k : ℕ) (u v : Wiener.Field a b) : Wiener.Field a b :=
  (i.choose k:ℂ) • (jet k u * jet (i-k) v)

theorem first_term (i : ℕ) (u v : Wiener.Field a b) : term i 0 u v = u*jet i v := by
  simp [term,zero_jet]

include p q₀
theorem jet_add (k : i ≤ 4) : jet i (u+v) = jet i u + jet i v := by
  funext y
  exact iteratedDeriv_add ((p y.1).of_le (by exact_mod_cast k)).contDiffAt
    ((q₀ y.1).of_le (by exact_mod_cast k)).contDiffAt

theorem jet_sub (k : i ≤ 4) : jet i (u-v) = jet i u - jet i v := by
  funext y
  exact iteratedDeriv_sub ((p y.1).of_le (by exact_mod_cast k)).contDiffAt
    ((q₀ y.1).of_le (by exact_mod_cast k)).contDiffAt

theorem jet_mul (k : i ≤ 4) :
    jet i (u*v) = ∑ r ∈ Finset.range (i+1), term i r u v := by
  funext y
  change iteratedDeriv i (Terminal.slice u y.1 * Terminal.slice v y.1) y.2 = _
  rw [iteratedDeriv_mul ((p y.1).of_le (by exact_mod_cast k)).contDiffAt
    ((q₀ y.1).of_le (by exact_mod_cast k)).contDiffAt,Finset.sum_apply]
  simp only [term,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,jet,mul_assoc]

def commutator (c u : Wiener.Field a b) := jet 4 (c*u) - c*jet 4 u

theorem commutator_eq : commutator u v =
    ∑ i ∈ Finset.range 4, term 4 (i+1) u v := by
  rw [commutator,jet_mul p q₀ le_rfl,Finset.sum_range_succ',first_term,add_sub_cancel_right]

end

/-! ## Fourth-order and lower-order derivative gains under multiplication -/

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t r H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {f g u v : Wiener.Field a b}

variable {c w z : Wiener.Field a b} {l : a ≤ b}
  {A B D : ℝ}

def Gains (N : ℤ) (j : ℕ) (L : ℝ) (u : Wiener.Field a b) (M : ℝ) :=
  ∀ i ≤ 4, Cap N j (jet i u) (gain L i * M)

theorem gain_mono (h : 1 ≤ L) (s : k ≤ i) : gain L k ≤ gain L i :=
  inv_anti₀ (pow_pos (zero_lt_one.trans_le h) _)
    (pow_le_pow_right₀ h (Nat.sub_le_sub_left s _))

theorem gain_top (L : ℝ) : gain L 4 = 1 := by simp [gain]

theorem Gains.nn (p : Gains N j L u M) : 0 ≤ M := by
  simpa only [gain_top,one_mul] using (p 4 le_rfl).nn

theorem Gains.add (p : Gains N j L u A) (q : Gains N j L v B)
    (d : Classical 4 u) (e : Classical 4 v) : Gains N j L (u+v) (A+B) := by
  intro i r
  rw [jet_add d e r,mul_add]
  exact (p i r).add (q i r)

theorem Gains.enlarge (p : Gains N j L u A) (h : 0 < L) (d : A ≤ B) : Gains N j L u B :=
  fun i r => (p i r).enlarge (mul_le_mul_of_nonneg_left d (gain_nn h _))

theorem Gains.lower (p : Gains N j L u A) (h : 1 ≤ L) (r : i ≤ 3) :
    Cap N j (jet i u) (L⁻¹*A) :=
  (p i (by omega)).enlarge (mul_le_mul_of_nonneg_right (lower_gain h r) p.nn)

theorem term_bound (p : Cap N j (jet k c) K) (q : Cap N j (jet (i-k) u) M) :
    Cap N j (term i k c u) ((i.choose k:ℝ)*(K*M)) := by
  have t := (p.mul q).smul (i.choose k:ℂ)
  simpa only [term,Complex.norm_natCast] using t

theorem binomial_bound (r : i ≤ 4) :
    (∑ k ∈ Finset.range (i+1), (i.choose k:ℝ)) ≤ 16 := by
  have u := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) r
  rw [← Nat.cast_sum,Nat.sum_range_choose]
  exact_mod_cast (show 2^i ≤ (16:ℕ) from u)

end

/-! ## The commutator always gains one inverse damping scale -/

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {f g u v : Wiener.Field a b}

variable {c w z : Wiener.Field a b} {l : a ≤ b}
  {A B D : ℝ}


variable (h : Multiplier l N j d c w K) (bL : 1 ≤ L) (p : Classical 4 u) (r : Gains N j L u M)

include h bL p r
theorem Multiplier.multiply : Gains N j L (c*u) (16*K*M) := by
  have k := h.bound.nn
  have s := r.nn
  intro i e
  rw [jet_mul h.regular p e]
  have y (m : ℕ) (z₀ : m ∈ Finset.range (i+1)) :
      Cap N j (term i m c u) ((i.choose m:ℝ)*(K*(gain L i*M))) := by
    have v : m ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp z₀)
    exact term_bound (h.space m (v.trans e))
      ((r _ (by omega)).enlarge (mul_le_mul_of_nonneg_right
        (gain_mono bL (Nat.sub_le _ _)) s))
  have z := Wiener.Bound.combine _ y
  rw [← Finset.sum_mul] at z
  have u := gain_nn (zero_lt_one.trans_le bL) i
  exact z.enlarge ((mul_le_mul_of_nonneg_right (binomial_bound e)
    (by positivity)).trans (le_of_eq (by ring)))

theorem Multiplier.commutator : Cap N j (commutator c u) (15*K*(L⁻¹*M)) := by
  rw [commutator_eq h.regular p]
  have y (m : ℕ) (d : m ∈ Finset.range 4) :
      Cap N j (term 4 (m+1) c u) ((Nat.choose 4 (m+1):ℝ)*(K*(L⁻¹*M))) :=
    term_bound (h.space _ (Finset.mem_range.mp d)) (r.lower bL (by omega))
  have z := Wiener.Bound.combine _ y
  have t : (∑ i ∈ Finset.range 4, (Nat.choose 4 (i+1):ℝ)) = 15 := by
    rw [← Nat.cast_sum]
    norm_num [Finset.sum_range_succ,Nat.choose]
  rw [← Finset.sum_mul,t,← mul_assoc] at z
  exact z

end

/-! ## The complete product error, including the time derivative -/

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {f g u v : Wiener.Field a b}

variable {c w z : Wiener.Field a b} {l : a ≤ b}
  {A B D : ℝ}


variable (h : Multiplier l N j d c w K) (bL : 1 ≤ L) (p : Classical 4 u) (r : Gains N j L u M)

def charge (c w u : Wiener.Field a b) := w*u + (1-c)*commutator c u
def cost (K : ℝ) := K+(1+K)*(15*K)

theorem cost_nn (k : 0 ≤ K) : 0 ≤ cost K := by unfold cost; positivity

theorem commutator_sub (c : Wiener.Field a b) (d : Classical 4 c)
    (s : Classical 4 u) (t : Classical 4 v) :
    commutator c (u-v) = commutator c u - commutator c v := by
  simp only [commutator,mul_sub,jet_sub (d.mul s) (d.mul t) le_rfl,jet_sub s t le_rfl]
  abel

theorem charge_sub (d : Classical 4 c) (s : Classical 4 u) (t : Classical 4 v) :
    charge c w (u-v) = charge c w u - charge c w v := by
  simp only [charge,commutator_sub c d s t,mul_sub]
  abel

include h bL p r
theorem Multiplier.charge_bound : Cap N j (charge c w u) (cost K*(L⁻¹*M)) := by
  have a := h.space 0 (by decide)
  have b := r.lower bL (i:=0) (by decide)
  rw [zero_jet] at a b
  have t := (Wiener.Bound.one N j).sub a
  have s := (h.bound.mul b).add (t.mul (h.commutator bL p r))
  exact s.enlarge (le_of_eq (by unfold cost; ring))

end

end Damped

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Damped.jet_mul
#print axioms MigrationGeometry.Carrier.Damped.commutator_eq
#print axioms MigrationGeometry.Carrier.Damped.Gains.add
#print axioms MigrationGeometry.Carrier.Damped.term_bound
#print axioms MigrationGeometry.Carrier.Damped.binomial_bound
#print axioms MigrationGeometry.Carrier.Damped.Multiplier.multiply
#print axioms MigrationGeometry.Carrier.Damped.Multiplier.commutator
#print axioms MigrationGeometry.Carrier.Damped.Multiplier.charge_bound
