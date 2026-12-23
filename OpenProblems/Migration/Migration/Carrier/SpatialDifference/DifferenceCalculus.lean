import Migration.Carrier.HeatFourier.HeatMultiplier

/-! # A local calculus of frequency differences with uniform product and reciprocal bounds -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace SpatialDifference

section
variable {m i j h k : ℕ} {x A B C D : ℝ} {f g : ℕ → ℂ} {z : ℂ}

def shift (f : ℕ → ℂ) (i : ℕ) := f (i+1)
def diff (x : ℝ) (f : ℕ → ℂ) (i : ℕ) := (x:ℂ) * (shift f i - f i)

def Jet (m : ℕ) (x A : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ i j : ℕ, i+j≤m → ‖(diff x)^[j] f i‖ ≤ A

theorem diff_shift (x : ℝ) (f : ℕ → ℂ) : diff x (shift f) = shift (diff x f) := rfl

theorem diff_add (x : ℝ) (f g : ℕ → ℂ) : diff x (f+g) = diff x f + diff x g := by
  funext i
  simp only [diff,shift,Pi.add_apply]
  ring

theorem diff_const (x : ℝ) (z : ℂ) : diff x (fun _ => z) = fun _ => 0 := by
  funext i; simp [diff,shift]

theorem diff_scale (x : ℝ) (z : ℂ) (f : ℕ → ℂ) :
    diff x (fun i => z*f i) = fun i => z*diff x f i := by
  funext i; simp only [diff,shift]; ring

theorem diff_mul (x : ℝ) (f g : ℕ → ℂ) :
    diff x (f*g) = diff x f * shift g + f * diff x g := by
  funext i; simp only [diff,shift,Pi.mul_apply,Pi.add_apply]; ring

theorem iter_scale (j : ℕ) (x : ℝ) (z : ℂ) (f : ℕ → ℂ) :
    (diff x)^[j] (fun i => z*f i) = fun i => z * (diff x)^[j] f i := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih,diff_scale,
      Function.iterate_succ_apply' (diff x) j f]

theorem iter_step (j : ℕ) (x : ℝ) (f : ℕ → ℂ) :
    (diff x)^[j] f = fun i => (x:ℂ)^j * (diff 1)^[j] f i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,diff_scale]
    funext i
    rw [Function.iterate_succ_apply' (diff 1)]
    simp only [diff,Complex.ofReal_one,one_mul,pow_succ,mul_assoc]

theorem iter_shift (j : ℕ) (x : ℝ) (f : ℕ → ℂ) :
    (diff x)^[j] (shift f) = shift ((diff x)^[j] f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,diff_shift,Function.iterate_succ_apply']

theorem iter_congr (e : ∀ i ≤ m, f i = g i) (v : i+j≤m) (x : ℝ) :
    (diff x)^[j] f i = (diff x)^[j] g i := by
  induction j generalizing i with
  | zero => exact e i v
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (diff x) j g]
    simp only [diff,shift]
    rw [ih (i:=i+1) (by omega),ih (i:=i) (by omega)]

end

/-! ## The discrete product rule with constants independent of the base frequency -/

section
variable {m i j h k : ℕ} {x A B C D : ℝ} {f g : ℕ → ℂ} {z : ℂ}
namespace Jet

theorem value (u : Jet m x A f) (v : i≤m) : ‖f i‖ ≤ A := u i 0 v

theorem nonneg (u : Jet m x A f) : 0 ≤ A := (norm_nonneg _).trans (u.value (Nat.zero_le _))

theorem mono (u : Jet m x A f) (e : A≤B) : Jet m x B f :=
  fun i j v => (u i j v).trans e

theorem congr (u : Jet m x A f) (e : ∀ i≤m, f i=g i) : Jet m x A g :=
  fun i j v => (congrArg norm (iter_congr e v x)).symm.le.trans (u i j v)

theorem of_le (u : Jet m x A f) (v : h≤m) : Jet h x A f := fun i j w => u i j (w.trans v)

theorem shifted (u : Jet (m+1) x A f) : Jet m x A (shift f) := by
  intro i j w
  rw [iter_shift]
  exact u (i+1) j (by omega)

theorem lower (u : Jet (m+1) x A f) : Jet m x A (diff x f) := by
  intro i j w
  rw [←Function.iterate_succ_apply]
  exact u i (j+1) (by omega)

theorem succ (u : ∀ i≤m+1, ‖f i‖≤A) (d : Jet m x A (diff x f)) :
    Jet (m+1) x A f := by
  intro i j w
  cases j with
  | zero => exact u i w
  | succ j => rw [Function.iterate_succ_apply]; exact d i j (by omega)

theorem const (m : ℕ) (x : ℝ) (z : ℂ) : Jet m x ‖z‖ (fun _ => z) := by
  induction m generalizing z with
  | zero => intro i j h; obtain rfl : j=0 := (by omega); exact le_rfl
  | succ m ih =>
    apply succ (fun _ _ => le_rfl)
    rw [diff_const]
    exact (ih 0).mono (by simp)

theorem add (u : Jet m x A f) (v : Jet m x B g) : Jet m x (A+B) (f+g) := by
  intro i j w
  have e : (diff x)^[j] (f+g) = (diff x)^[j] f + (diff x)^[j] g := by
    clear w
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih,diff_add,Function.iterate_succ_apply',
        Function.iterate_succ_apply']
  rw [e,Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (u i j w) (v i j w))

theorem scale (u : Jet m x A f) (z : ℂ) : Jet m x (‖z‖*A) (fun i => z*f i) := by
  intro i j w
  rw [iter_scale,norm_mul]
  exact mul_le_mul_of_nonneg_left (u i j w) (norm_nonneg _)

theorem neg (u : Jet m x A f) : Jet m x A (-f) := by
  simpa only [neg_mul,one_mul,norm_neg,norm_one,Pi.neg_def] using u.scale (-1)

theorem sub (u : Jet m x A f) (v : Jet m x B g) : Jet m x (A+B) (f-g) := by
  rw [sub_eq_add_neg]; exact u.add v.neg

theorem mul (u : Jet m x A f) (v : Jet m x B g) : Jet m x (2^m*A*B) (f*g) := by
  have r {m : ℕ} {f g : ℕ → ℂ} (u : Jet m x A f) (v : Jet m x B g) (i : ℕ) (w : i≤m) : ‖(f*g) i‖ ≤ 2^m*A*B := by
    rw [Pi.mul_apply,norm_mul]
    have e := mul_le_mul (u.value w) (v.value w) (norm_nonneg _) u.nonneg
    rw [mul_assoc]
    exact e.trans (le_mul_of_one_le_left (mul_nonneg u.nonneg v.nonneg)
      (one_le_pow₀ (by norm_num)))
  induction m generalizing f g with
  | zero => intro i j w; obtain rfl : j=0 := (by omega); exact r u v i w
  | succ m ih =>
    apply succ (r u v)
    rw [diff_mul]
    have a := ih u.lower v.shifted
    have b := ih (u.of_le (Nat.le_succ _)) v.lower
    apply (a.add b).mono
    rw [pow_succ]
    exact le_of_eq (by ring)

end Jet

end

/-! ## Reciprocals on a finite frequency window with two lower bounds -/

section
variable {m i j h k : ℕ} {x A B C D : ℝ} {f g : ℕ → ℂ} {z : ℂ}

def invCost (C : ℝ) : ℕ → ℝ
  | 0 => 1
  | m+1 => 1 + (2^m)^2 * invCost C m ^ 2 * C

theorem invCost_ge (p : 0≤C) (m : ℕ) : 1 ≤ invCost C m := by
  cases m with
  | zero => exact le_rfl
  | succ m => rw [invCost]; exact le_add_of_nonneg_right (by positivity)

theorem diff_inv (x : ℝ) (a : f i ≠ 0) (b : f (i+1) ≠ 0) :
    diff x (f⁻¹) i = ((-diff x f) * shift (f⁻¹) * f⁻¹) i := by
  simp only [diff,shift,Pi.mul_apply,Pi.inv_apply,Pi.neg_apply]
  field_simp
  ring

theorem Jet.inv (u : Jet m x A f) (p : 0<A) (c : 0≤C) (d : 0≤D)
    (e : ∀ i≤m, f i ≠ 0) (v : ∀ i≤m, A * ‖(f i)⁻¹‖ ≤ C)
    (b : ∀ i≤m, ‖(f i)⁻¹‖ ≤ D) : Jet m x (invCost C m * D) f⁻¹ := by
  induction m generalizing D f with
  | zero =>
    intro i j t
    obtain rfl : j=0 := by omega
    rw [invCost,one_mul]
    exact b i t
  | succ m ih =>
    apply Jet.succ
    · exact fun i h => (b i h).trans (le_mul_of_one_le_left d (invCost_ge c _))
    have h := ih (u.of_le (Nat.le_succ _)) d (fun i a => e i (by omega))
      (fun i a => v i (by omega)) (fun i a => b i (by omega))
    have z : Jet m x (invCost C m * (C/A)) (shift f⁻¹) := by
      change Jet m x _ (shift f)⁻¹
      apply ih u.shifted (div_nonneg c p.le)
      · exact fun i a => e (i+1) (by omega)
      · exact fun i a => v (i+1) (by omega)
      intro i a
      rw [le_div_iff₀ p,mul_comm]
      exact v (i+1) (by omega)
    apply ((u.lower.neg.mul z).mul h).congr (g:=diff x f⁻¹)
      (fun i a => (diff_inv x (e i (by omega)) (e (i+1) (by omega))).symm) |>.mono
    rw [invCost,add_mul,one_mul]
    apply le_trans _ (le_add_of_nonneg_left d)
    exact le_of_eq (by field_simp)

end

/-! ## Powers, sums and extraction of unscaled forward differences -/

section
variable {m i j h k : ℕ} {x A B C D : ℝ} {f g : ℕ → ℂ} {z : ℂ}
namespace Jet

theorem pow (u : Jet m x A f) (k : ℕ) : Jet m x ((2^m*A)^k) (f^k) := by
  induction k with
  | zero =>
    simpa only [pow_zero,norm_one,Pi.one_def] using Jet.const m x (1:ℂ)
  | succ k ih =>
    rw [pow_succ',pow_succ']
    exact u.mul ih

theorem sum {ι : Type*} {s : Finset ι} {F : ι → ℕ → ℂ} {V : ι → ℝ}
    (u : ∀ a∈s, Jet m x (V a) (F a)) :
    Jet m x (∑ a∈s, V a) (fun i => ∑ a∈s, F a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Jet.const m x (0:ℂ)
  | @insert a s ha ih =>
    have h := (u a (Finset.mem_insert_self _ _)).add
      (ih (fun b hb => u b (Finset.mem_insert_of_mem hb)))
    simp only [Finset.sum_insert ha]
    exact h

theorem extract (u : Jet m x A f) (p : 0≤x) (w : i+j≤m) :
    x^j * ‖(diff 1)^[j] f i‖ ≤ A := by
  have h := u i j w
  rw [iter_step,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p] at h
  exact h

theorem divide (u : Jet m x A (fun i => z*f i)) (r : A≤‖z‖*B) (p : z≠0) :
    Jet m x B f := by
  intro i j h
  have b := (u i j h).trans r
  rw [iter_scale,norm_mul] at b
  exact le_of_mul_le_mul_left b (norm_pos_iff.mpr p)

end Jet

end

end SpatialDifference

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SpatialDifference.iter_step
#print axioms MigrationGeometry.Carrier.SpatialDifference.iter_congr
#print axioms MigrationGeometry.Carrier.SpatialDifference.Jet.mul
#print axioms MigrationGeometry.Carrier.SpatialDifference.Jet.scale
#print axioms MigrationGeometry.Carrier.SpatialDifference.Jet.inv
#print axioms MigrationGeometry.Carrier.SpatialDifference.Jet.sum
#print axioms MigrationGeometry.Carrier.SpatialDifference.Jet.extract
