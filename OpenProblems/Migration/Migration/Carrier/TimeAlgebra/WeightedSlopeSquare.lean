import Migration.Carrier.TimeAlgebra.HeatIntegral

/-! # The weighted slope square and derivative in (4.11) without logarithmic loss -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TimeAlgebra

section
open TimeFourier
variable {k j ℓ : ℕ} {N ξ η x y : ℝ}
open HeatFourier SlowHeat
variable {J : ℕ} {α r : ℝ}
open HeatFourier.Odd Finset
variable {B : Band} {D e t q : ℝ}
namespace Square
variable {A : ℝ} {U : ℝ → ℝ → ℂ} {g : ℝ → ℝ}

def Z (B : Band) (J : ℕ) (e D t q : ℝ) := field B J e D Odd.slope t q
def H (B : Band) (e D q : ℝ) := B.limit e D * cos q
def W (B : Band) (J : ℕ) (e D t q : ℝ) :=
  damp (1/2) t * (Z B J e D t q ^ 2 - H B e D q ^ 2)
def Wt (B : Band) (J : ℕ) (e D t q : ℝ) := deriv (fun x => W B J e D x q) t

theorem harmonic (p : 0≤D) (s : 0≤e) (d : e≤D) (B : Band) (q : ℝ) :
    |H B e D q| ≤ 2*D := by
  have h := B.limit_small p e
  have k : B.limit e D ≤ e+D := by
    have z := weight_nonneg B p
    have w (i : ℕ) : 0 ≤ Odd.weight B D i * mode i := mul_nonneg (z i) (mode_pos _).le
    have l := single_le_sum (s:=range B.m) (f:=fun i => Odd.weight B D i * mode i)
      (fun i _ => w i) (mem_range.mpr B.pos)
    rw [total B D,Odd.weight,B.first,show mode 0=1 by norm_num [mode],mul_one,mul_one] at l
    exact add_le_add le_rfl l
  rw [H,abs_mul,abs_of_nonneg (s.trans h.1)]
  exact (mul_le_of_le_one_right (s.trans h.1) (abs_cos_le_one _)).trans (by linarith)

theorem Z_eq (B : Band) (J : ℕ) (e D t q : ℝ) :
    Z B J e D t q = H B e D q + transient B J 0 D Odd.slope t q := by
  simp [Z,H,field,Odd.slope,mode]

theorem W_past (B : Band) (J : ℕ) (e D q : ℝ) (h : t≤0) :
    W B J e D t q = exp (-t/2) * (B.Z e D t q^2 - (B.limit e D*cos q)^2) := by
  rw [W,Z,H,(past B J h e D q).2.1,damp,show -(1/2)*t = -t/2 by ring]

theorem derivative (h : 0<J) (B : Band) (e D t q : ℝ) :
    HasDerivAt (fun x => W B J e D x q)
      (damp (1/2) t * (transient B J 1 D Odd.slope t q * Z B J e D t q) * 2 +
        W B J e D t q * (-1/2)) t := by
  have v : HasDerivAt (fun x => Z B J e D x q) (transient B J 1 D Odd.slope t q) t :=
    field_t B h e D t q Odd.slope
  have b := ((hasDerivAt_id' t).const_mul (-(1/2))).exp
  apply (b.mul ((v.pow 2).sub_const (H B e D q ^ 2))).congr_deriv
  unfold W damp
  norm_num
  ring

end Square

end

/-! ## The same bound covers both factors of the square identity and any differentiated transient -/

section
open TimeFourier
variable {k j ℓ : ℕ} {N ξ η x y : ℝ}
open HeatFourier SlowHeat
variable {J : ℕ} {α r : ℝ}
open HeatFourier.Odd Finset
variable {B : Band} {D e t q : ℝ}
namespace Square
variable {A : ℝ} {U : ℝ → ℝ → ℂ} {g : ℝ → ℝ}

def price (J k : ℕ) :=
  2^(k+2) * (32 * fee J * budget J k) + 4 * budget J k

theorem price_pos (J k : ℕ) : 0 < price J k := by
  have := fee_pos J
  have := budget_pos J k
  unfold price
  positivity

theorem mixed (p : 0≤D) (n : 2≤N) (u : B.cap ≤ N^2) (l : 2≤k) (w : j+k≤J)
    (c : Continuous g) (b : ∀ q, |g q|≤4*D) :
    ∃ U, Records k N 0 (price J k * B.cap^j * D^2)
      (fun t q => damp (1/2) t * (transient B J j D Odd.slope t q *
        (transient B J 0 D Odd.slope t q + g q))) U := by
  have a : (1/2:ℝ)∈Set.Icc 0 (1/2) := ⟨by norm_num,le_rfl⟩
  have o : (0:ℝ)∈Set.Icc 0 (1/2) := ⟨le_rfl,by norm_num⟩
  have z : 0+k≤J := by omega
  have v : 1≤k := by omega
  have h := slope_estimate B p a n u v w
  have d := slope_estimate B p o n u v z
  have m := multiply h d (slope_mass p a (by omega) B) (slope_mass p o (by omega) B) n l
  rw [add_zero] at m
  have y := apply_damp (m.plus (h.times c b) n v)
  refine ⟨_,(y.mono (B:=price J k * B.cap^j * D^2) ?_).congr ?_⟩
  · exact le_of_eq (by unfold price; ring)
  intro t q
  rw [mul_add (transient B J j D Odd.slope t q)]

end Square

end

/-! ## Simultaneous type-zero estimates for the weighted square and its derivative -/

section
open TimeFourier
variable {k j ℓ : ℕ} {N ξ η x y : ℝ}
open HeatFourier SlowHeat
variable {J : ℕ} {α r : ℝ}
open HeatFourier.Odd Finset
variable {B : Band} {D e t q : ℝ}
namespace Square
variable {A : ℝ} {U : ℝ → ℝ → ℂ} {g : ℝ → ℝ}

def Joint (B : Band) (J k : ℕ) (N e D M : ℝ) : Prop :=
  ∃ A A' U V, A+A'≤M ∧ Records k N 0 A (W B J e D) U ∧ Records k N 0 A' (Wt B J e D) V

theorem joint (p : 0≤D) (s : 0≤e) (d : e≤D) (n : 2≤N) (u : B.cap ≤ N^2)
    (l : 2≤k) (w : k+1≤J) :
    Joint B J k N e D (4 * price J k * B.cap * D^2) := by
  have c : Continuous (H B e D) := continuous_const.mul continuous_cos
  have m : 1≤B.cap := by
    have v : 1≤(B.m:ℝ) := by exact_mod_cast B.pos
    unfold Band.cap
    nlinarith
  have r : 1≤k := by omega
  obtain ⟨U,h⟩ := mixed p n u l (j:=0) (J:=J) (by omega)
    (c.const_mul 2) (fun q => by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [harmonic p s d B q])
  have a : Records k N 0 (price J k * D^2) (W B J e D) U := by
    rw [pow_zero,mul_one] at h
    apply h.congr
    intro t q
    rw [W,Z_eq]
    ring
  obtain ⟨V,i⟩ := mixed p n u l (j:=1) (J:=J) (by omega) c
    (fun q => (harmonic p s d B q).trans (by linarith))
  rw [pow_one] at i
  have b := (scalar i 2).plus (scalar a (-1/2)) n r
  refine ⟨_,_,_,_,?_,a,b.congr ?_⟩
  · norm_num
    have z := mul_pos (price_pos J k) (show 0<B.cap by linarith)
    have x := price_pos J k
    nlinarith only [mul_le_mul_of_nonneg_right m (mul_nonneg x.le (sq_nonneg D)),
      mul_nonneg z.le (sq_nonneg D)]
  intro t q
  rw [Wt,(derivative (by omega : 0<J) B e D t q).deriv,Z_eq,add_comm (H B e D q)]

end Square

end

/-! ## The exponent in (4.11) with a common threshold and no logarithmic loss -/

section
open TimeFourier
variable {k j ℓ : ℕ} {N ξ η x y : ℝ}
open HeatFourier SlowHeat
variable {J : ℕ} {α r : ℝ}
open HeatFourier.Odd Finset
variable {B : Band} {D e t q : ℝ}
namespace Square
variable {A : ℝ} {U : ℝ → ℝ → ℂ} {g : ℝ → ℝ}
open SlowHeat.Parameters
variable {κ : ℝ}

theorem cap_le (n : 16≤N) (b : B.m=count N) : B.cap ≤ N^2 := by
  have i : 1≤N := by linarith
  have z := rpow_le_rpow_of_exponent_le i (by norm_num : (46/100:ℝ) ≤ 1)
  rw [rpow_one] at z
  nlinarith [cap_bound i b]

theorem cap_times_peak (n : 1≤N) (b : B.m=count N) :
    B.cap * peak N^2 ≤ 16 * N^(-(110/100:ℝ)) := by
  have p := zero_lt_one.trans_le n
  apply (mul_le_mul_of_nonneg_right (cap_bound n b) (sq_nonneg _)).trans_eq
  rw [peak,mul_assoc,pow_two,←rpow_add p,←rpow_add p]
  norm_num

theorem at_scale (n : 16≤N) (b : B.m=count N) (a : admissible κ)
    (l : 2≤k) (w : k+1≤J) :
    Joint B J k N (base N κ) (peak N) (64 * price J k * N^(-(110/100:ℝ))) := by
  have p : 0<N := by linarith
  have i : 1≤N := by linarith
  obtain ⟨A,A',U,V,h,r,s⟩ := joint (peak_pos p).le (base_pos p κ).le
    (base_size i a).2 (by linarith : 2≤N) (cap_le n b) l w
  refine ⟨A,A',U,V,h.trans ?_,r,s⟩
  have := price_pos J k
  rw [mul_assoc (4*price J k)]
  exact (mul_le_mul_of_nonneg_left (cap_times_peak i b)
    (by positivity : 0 ≤ 4*price J k)).trans_eq (by ring)

theorem Wt_past (h : t≤0) (w : 0<J) (B : Band) (e D q : ℝ) :
    Wt B J e D t q = deriv (fun x => exp (-x/2) *
      (B.Z e D x q^2 - (B.limit e D*cos q)^2)) t := by
  have d := derivative w B e D t q
  rw [Wt,d.deriv,Z,(past B J h e D q).2.1,slope_t B J h e D q,W_past B J e D q h]
  have v := (B.Z_t e D t q).differentiableAt.hasDerivAt
  have g := (((hasDerivAt_id' t).neg).div_const 2).exp
  apply Eq.trans _ (g.mul ((v.pow 2).sub_const ((B.limit e D*cos q)^2))).deriv.symm
  unfold damp
  norm_num
  ring_nf

end Square

end

end TimeAlgebra

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeAlgebra.Square.derivative
#print axioms MigrationGeometry.Carrier.TimeAlgebra.Square.W_past
#print axioms MigrationGeometry.Carrier.TimeAlgebra.Square.mixed
#print axioms MigrationGeometry.Carrier.TimeAlgebra.Square.joint
#print axioms MigrationGeometry.Carrier.TimeAlgebra.Square.at_scale
#print axioms MigrationGeometry.Carrier.TimeAlgebra.Square.Wt_past
