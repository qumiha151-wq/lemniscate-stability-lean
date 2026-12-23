import Migration.Carrier.SpatialDifference.HeatSymbolDifferences
import Migration.Carrier.SlowHeat.OddModes

/-! # All-order differences of smooth sampled data and of the odd band cutoff -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace SpatialDifference

section
variable {m i j h k : ℕ} {x A B C D : ℝ} {f g : ℕ → ℂ} {z : ℂ}
open HeatFourier TimeFourier
variable {s α N ξ : ℝ} {J : ℕ}
open SlowHeat
variable {F : ℝ → ℂ} {u d : ℝ}

def sample (F : ℝ → ℂ) (d u : ℝ) (i : ℕ) := F (u+i*d)

theorem sample_step (F : ℝ → ℂ) (d u : ℝ) :
    sample F d (u+d) = shift (sample F d u) := by
  funext i
  simp only [sample,shift,Nat.cast_add,Nat.cast_one]
  congr 1
  ring

theorem sample_deriv (a : Differentiable ℝ F) (j : ℕ) (d u : ℝ) (i : ℕ) :
    HasDerivAt (fun x => (diff 1)^[j] (sample F d x) i)
      ((diff 1)^[j] (sample (deriv F) d u) i) u := by
  induction j generalizing i with
  | zero => exact (a (u+i*d)).hasDerivAt.comp_add_const u (i*d)
  | succ j ih =>
    simp only [Function.iterate_succ_apply',diff,shift,Complex.ofReal_one,one_mul]
    exact (ih (i+1)).sub (ih i)

theorem sample_bound (a : ContDiff ℝ ∞ F) (b : ∀ t, ‖iteratedDeriv j F t‖≤C)
    (d u : ℝ) (i : ℕ) :
    ‖(diff 1)^[j] (sample F d u) i‖ ≤ C * |d|^j := by
  induction j generalizing F u with
  | zero =>
    rw [pow_zero,mul_one]
    change ‖F (u+i*d)‖≤C
    simpa only [iteratedDeriv_zero] using b (u+i*d)
  | succ j ih =>
    obtain ⟨r,s⟩ := contDiff_infty_iff_deriv.mp a
    simp only [iteratedDeriv_succ'] at b
    have v := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (sample_deriv r j d x i).hasDerivWithinAt)
      (fun x _ => ih s b x) (mem_univ u) (mem_univ (u+d))
    rw [sample_step,iter_shift,add_sub_cancel_left,Real.norm_eq_abs] at v
    rw [Function.iterate_succ_apply',diff,Complex.ofReal_one,one_mul,pow_succ,←mul_assoc]
    exact v

theorem sample_jet (a : ContDiff ℝ ∞ F) (p : 0≤x) (q : 0≤C)
    (b : ∀ j≤m, ∀ t, ‖iteratedDeriv j F t‖ ≤ C) (l : x*|d|≤4) (u : ℝ) :
    Jet m x (C*4^m) (sample F d u) := by
  intro i j w
  rw [iter_step,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
  calc
    _ ≤ x^j * (C*|d|^j) := mul_le_mul_of_nonneg_left (sample_bound a (b j (by omega)) _ _ _)
      (by positivity)
    _ = C * (x*|d|)^j := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) l j).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))) q

end

/-! ## The smooth band cutoff has bounded scaled differences of arbitrary order -/

section
variable {m i j h k : ℕ} {x A B C D : ℝ} {f g : ℕ → ℂ} {z : ℂ}
open HeatFourier TimeFourier
variable {s α N ξ : ℝ} {J : ℕ}
open SlowHeat
variable {F : ℝ → ℂ} {u d : ℝ}

def profile (x : ℝ) : ℂ := ↑(cutoff x)

theorem profile_smooth : ContDiff ℝ ∞ profile :=
  Complex.ofRealCLM.contDiff.comp cutoff_smooth

theorem profile_one (j : ℕ) : ∃ C : ℝ, 1≤C ∧ ∀ x, ‖iteratedDeriv j profile x‖≤C := by
  have d := profile_smooth.continuous_iteratedDeriv j (by exact_mod_cast (le_top : (j:ℕ∞)≤⊤))
  obtain ⟨C,h⟩ := (isCompact_Icc (a:=(1:ℝ)) (b:=2)).exists_bound_of_continuousOn d.continuousOn
  refine ⟨max 1 C,le_max_left _ _,fun x => ?_⟩
  by_cases u : x<1
  · have e : profile =ᶠ[𝓝 x] fun _ => (1:ℂ) := by
      filter_upwards [gt_mem_nhds u] with y hy
      rw [profile,cutoff_unit (le_of_lt hy),Complex.ofReal_one]
    rw [e.iteratedDeriv_eq,iteratedDeriv_const]
    split <;> simp
  by_cases v : 2<x
  · have e : profile =ᶠ[𝓝 x] fun _ => (0:ℂ) := by
      filter_upwards [lt_mem_nhds v] with y hy
      rw [profile,cutoff_stop (le_of_lt hy),Complex.ofReal_zero]
    rw [e.iteratedDeriv_eq,iteratedDeriv_const]
    simp
  exact (h x ⟨le_of_not_gt u,le_of_not_gt v⟩).trans (le_max_right _ _)

def smoothBound (m : ℕ) := ∑ j∈Finset.range (m+1), (profile_one j).choose

theorem smoothBound_le (v : j≤m) : (profile_one j).choose ≤ smoothBound m :=
  Finset.single_le_sum (f:=fun i => (profile_one i).choose)
    (fun i _ => zero_le_one.trans (profile_one i).choose_spec.1)
    (Finset.mem_range.mpr (by omega))

theorem smoothBound_pos (m : ℕ) : 0 < smoothBound m :=
  (zero_lt_one.trans_le (profile_one 0).choose_spec.1).trans_le (smoothBound_le (Nat.zero_le m))

theorem cutoff_jet (p : 2≤x) (n : 0<N) (w : x≤2*N) (m : ℕ) :
    Jet m x (smoothBound m * 4^m) (fun i => profile (freq x i/N)) := by
  have l : x*|2/N| ≤ 4 := by
    rw [abs_of_pos (by positivity),←mul_div_assoc,div_le_iff₀ n]
    linarith
  have b (j : ℕ) (h : j≤m) (t : ℝ) :=
    ((profile_one j).choose_spec.2 t).trans (smoothBound_le h)
  apply (sample_jet profile_smooth (by linarith : 0≤x) (smoothBound_pos m).le b l (x/N)).congr
  intro i _
  unfold sample freq
  congr 1
  ring

end

end SpatialDifference

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SpatialDifference.sample_bound
#print axioms MigrationGeometry.Carrier.SpatialDifference.sample_jet
#print axioms MigrationGeometry.Carrier.SpatialDifference.cutoff_jet
