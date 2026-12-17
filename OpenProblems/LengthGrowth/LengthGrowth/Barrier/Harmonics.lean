import LengthGrowth.Barrier.Witness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The two real harmonic bases and their integer encodings. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Barrier
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Polynomial Finset
open LengthGrowth.RotatingFront.Short.Middle

open Real

def phase (t : ℝ) : ℂ := Complex.exp (↑(π-t)*Complex.I)
def wave (j : ℕ) (t : ℝ) : ℝ := 2*cos (j*(π-t))
def drift (t : ℝ) := 2*sin (π-t)

def second : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | j+2, t => second j t + wave (j+1) t

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_wave (j : ℕ) (t : ℝ) :
    (wave j t : ℂ) = phase t ^ j + (phase t ^ j)⁻¹ := by
  unfold phase wave
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_cos,
    Complex.ofReal_natCast,← Complex.exp_nat_mul,← Complex.exp_neg]
  set v := ((j:ℂ)*↑(π-t))
  rw [← mul_assoc, ← neg_mul, Complex.exp_mul_I,Complex.exp_mul_I]
  simp only [Complex.cos_neg,Complex.sin_neg]
  ring

theorem second_sin (j : ℕ) (t : ℝ) :
    second j t * sin (π-t) = sin (j*(π-t)) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [second]
  | one => simp [second]
  | more j ih _ =>
    rw [second,add_mul,ih,wave]
    have a : (j:ℝ)*(π-t) = (↑(j+1:ℕ):ℝ)*(π-t)-(π-t) := by push_cast; ring
    have b : (↑(j+2:ℕ):ℝ)*(π-t) = (↑(j+1:ℕ):ℝ)*(π-t)+(π-t) := by push_cast; ring
    rw [a,b,sin_add,sin_sub]
    ring

theorem wave_deriv (j : ℕ) (t : ℝ) :
    HasDerivAt (wave j) (drift t * (j * second j t)) t := by
  apply (((((hasDerivAt_id' t).const_sub π).const_mul (j:ℝ)).cos).const_mul 2).congr_deriv
  unfold drift
  rw [←second_sin]
  ring

theorem wave_start (j : ℕ) : wave j 0 = 2*(-1:ℝ)^j := by
  simp [wave,Real.cos_nat_mul_pi]

theorem wave_stop (j : ℕ) : wave j π = 2 := by simp [wave]

def pair (B : ℤ) (N j : ℕ) : ℤ := B^(N+j)+B^(N-j)
def gap (B : ℤ) (N j : ℕ) : ℤ := B^(N+j)-B^(N-j)

theorem wave_mark {N j : ℕ} (t : ℝ) {B : ℤ} (hb : 2 ≤ B) (h : j ≤ N) :
    Mark B (phase t) N 2 (pair B N j) (wave j t) := by
  have hB : (B:ℂ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  have hz : phase t ≠ 0 := Complex.exp_ne_zero _
  refine ⟨monomial (N+j) 1 + monomial (N-j) 1,
    (natDegree_add_le _ _).trans (max_le
      ((natDegree_monomial_le _).trans (by omega))
      ((natDegree_monomial_le _).trans (by omega))),
    (mass_plus _ _).trans ?_,?_,?_,?_⟩
  · rw [mass_monomial,mass_monomial]
    norm_num
  · rw [eval_add,eval_monomial,eval_monomial,one_mul,one_mul]
    rfl
  · simp only [atC,eval₂_add,eval₂_monomial,map_one,one_mul,pair,
      Int.cast_add,Int.cast_pow,inv_pow,add_mul]
    rw [show (2*N) = N+j+(N-j) by omega,pow_add (B:ℂ) (N+j) (N-j)]
    field_simp
    ring
  · simp only [atC,eval₂_add,eval₂_monomial,map_one,one_mul,phase_wave,
      pow_add,pow_sub₀ _ hz h,mul_add]

end

section

open Polynomial Finset
open LengthGrowth.RotatingFront.Short.Middle

open Real

/-- The derivative basis has two fewer modes after subtracting its top wave. -/
theorem second_mark {N j : ℕ} (t : ℝ) {B : ℤ} (hb : 2 ≤ B) (h : j ≤ N) :
    ∃ u : ℤ, (B^2-1)*u = B*gap B N j ∧
      Mark B (phase t) N j u (second j t) := by
  induction j using Nat.twoStepInduction with
  | zero =>
    refine ⟨0, by simp [gap],?_⟩
    simpa [second] using Mark.const B (phase t) N 0
  | one =>
    refine ⟨B^N,?_,?_⟩
    · have e : B^(N-1+1) = B^N := by rw [Nat.sub_add_cancel h]
      rw [pow_succ] at e
      rw [gap,pow_succ,mul_sub,mul_comm B (B^(N-1)),e]
      ring
    · simpa [second] using Mark.const B (phase t) N 1
  | more j ih _ =>
    obtain ⟨u,hu,a⟩ := ih (by omega)
    refine ⟨u + pair B N (j+1),?_,?_⟩
    · rw [mul_add,hu,gap,pair,gap]
      rw [show N+(j+1)=N+j+1 by omega,show N+(j+2)=N+j+2 by omega,
        show N-j=N-(j+2)+2 by omega,show N-(j+1)=N-(j+2)+1 by omega]
      rw [pow_add B (N+j) 2,pow_add B (N-(j+2)) 2,pow_succ B (N+j),
        pow_succ B (N-(j+2))]
      ring
    · rw [second]
      push_cast
      exact a.add (wave_mark t hb (by omega))

/-- A list of signed cosine coefficients, starting at index j. -/
def mix {A : Type*} [Ring A] (f : ℕ → A) (j : ℕ) (xs : List ℤ) : A :=
  match xs with
  | [] => 0
  | u :: rest => u*f j + mix f (j+1) rest

def total : List ℤ → ℤ
  | [] => 0
  | u::us => |u| + total us

theorem total_nonneg (xs : List ℤ) : 0 ≤ total xs := by
  induction xs <;> simp only [total] <;> positivity

def mode (j : ℕ) (xs : List ℤ) (t : ℝ) := mix (fun i => wave i t) j xs
def speed (j : ℕ) (xs : List ℤ) (t : ℝ) := mix (fun i => i*second i t) j xs

theorem dmode (j : ℕ) (xs : List ℤ) (t : ℝ) :
    HasDerivAt (mode j xs) (drift t * speed j xs t) t := by
  induction xs generalizing j with
  | nil =>
    simp only [speed,mix,mul_zero]
    exact hasDerivAt_const t (0:ℝ)
  | cons a rest ih =>
    apply (((wave_deriv j t).const_mul (a:ℝ)).add (ih (j+1))).congr_deriv
    simp only [speed,mix]
    ring

theorem ends (xs : List ℤ) (j : ℕ) :
    mode j xs 0 = (mix (fun i => 2*(-1:ℤ)^i) j xs : ℤ) ∧
    mode j xs π = (mix (fun _ => (2:ℤ)) j xs : ℤ) := by
  induction xs generalizing j with
  | nil => simp [mode,mix]
  | cons a rest ih =>
    have b := ih (j+1)
    unfold mode at *
    simp only [mix,wave_start,wave_stop] at b ⊢
    push_cast
    rw [b.1,b.2]
    exact ⟨rfl,rfl⟩

end

section

open Polynomial Finset
open LengthGrowth.RotatingFront.Short.Middle

open Real

def terms (B : ℤ) (N i : ℕ) : ℤ := i * gap B N i

theorem mix_mark {N j : ℕ} (xs : List ℤ) (t : ℝ) {B : ℤ} (hb : 2 ≤ B)
    (h : j+xs.length ≤ N+1) :
    Mark B (phase t) N (2*total xs) (mix (pair B N) j xs) (mode j xs t) ∧
    ∃ u : ℤ, (B^2-1)*u = B*mix (terms B N) j xs ∧
      Mark B (phase t) N ((N:ℤ)^2*total xs) u (speed j xs t) := by
  induction xs generalizing j with
  | nil =>
    refine ⟨?_,0, by simp [mix],?_⟩
    · simpa [mode,total,mix] using Mark.const B (phase t) N 0
    · simpa [speed,total,mix] using Mark.const B (phase t) N 0
  | cons a rest ih =>
    rw [List.length_cons] at h
    have hj : j ≤ N := by omega
    obtain ⟨b,u,hu,d⟩ := ih (j:=j+1) (by omega)
    obtain ⟨w,hw,e⟩ := second_mark t hb hj
    refine ⟨?_,a*((j:ℤ)*w)+u,?_,?_⟩
    · have f := ((wave_mark t hb hj).scalar a).add b
      rw [total,mul_add,mul_comm (2:ℤ) |a|]
      simpa only [Int.cast_id,mode,mix] using f
    · simp only [mix,terms,Int.cast_id]
      linear_combination hu + a*j*hw
    · have f := ((e.scalar j).scalar a).add d
      rw [Int.abs_natCast,Int.cast_natCast] at f
      simp only [speed,mix,total]
      unfold speed at d
      simp only [speed] at f
      apply f.enlarge
      calc
        _ = (j:ℤ)^2*|a|+(N:ℤ)^2*total rest := by ring
        _ ≤ (N:ℤ)^2*|a|+(N:ℤ)^2*total rest := by
          gcongr
        _ = _ := by ring

def high : ℤ := 2^1664
def width : ℕ := 576
def grid : ℤ := 2^129

theorem high_ok : 2 ≤ high := by decide +kernel
theorem grid_pos : 0 < grid := by decide

def word (n : ℕ) : ℤ := ↑((1:ℕ) <<< (1664*n))
theorem word_spec (n : ℕ) : word n = high^n := by
  simp only [word,Nat.shiftLeft_eq,one_mul,Int.natCast_pow,high,pow_mul]
  norm_num

def val (l : List ℤ) : ℤ :=
  mix (fun j => word (width+j)+word (width-j)) 0 l
def dif (l : List ℤ) : ℤ :=
  (high*mix (fun j => (j:ℤ)*(word (width+j)-word (width-j))) 0 l) / (high^2-1)

theorem marks (l : List ℤ) (t : ℝ) (h : l.length ≤ width+1) :
    Mark high (phase t) width (2*total l) (val l) (mode 0 l t) ∧
    Mark high (phase t) width ((width:ℤ)^2*total l) (dif l) (speed 0 l t) := by
  obtain ⟨a,u,c,d⟩ := mix_mark (j:=0) l t high_ok (by simpa)
  refine ⟨?_,?_⟩
  · unfold val
    simp only [word_spec]
    exact a
  have hpos : 0 < high^2-1 := by nlinarith only [high_ok]
  unfold dif
  simp only [word_spec]
  unfold terms gap at c
  rw [← c,Int.mul_ediv_cancel_left _ hpos.ne']
  exact d

end

end LengthGrowth.Barrier
