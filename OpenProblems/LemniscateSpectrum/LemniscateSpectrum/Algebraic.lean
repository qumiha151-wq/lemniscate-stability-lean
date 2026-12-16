import LemniscateSpectrum.Inverse
import LemniscateSpectrum.Domain

/-! Lifting generalized eigenfunctions and transferring the gap to the full spectrum. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace LemniscateSpectrum
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

open Periodic
namespace Cell
variable {P L : ℝ} {C : Cell P} {n : ℕ} {w : ℂ} {X Y : Jet}

theorem response_interior (C : Cell P) (w : ℂ) (v : Data)
    {f : Space L} {g : ℝ → ℂ} (c : Continuous g) (a : ⇑f =ᵐ[Periodic.measure L] g) :
    C.Interior w f (C.ivp w g v).data := by
  have e := C.path_rate w v c
  have h := continuous_iff_continuousAt.mpr fun t => (e t).continuousAt
  refine ⟨h.continuousOn,fun t ht => ?_⟩
  have d := force_deriv (primitive_derivative c.continuousOn a t ht)
  exact ((e t).hasDerivWithinAt.sub d).congr_deriv (add_sub_cancel_right _ _)

theorem response_periodic (p : Function.Periodic X.f (n*P)) (s : Y.Smooth)
    (e : ∀ x, C.op Y x = w*Y.f x + X.f x) (k : Y.data (n*P) = Y.data 0) :
    Function.Periodic Y.f (n*P) := by
  let Z := (Y.shift (n*P)).lin Y 1 (-1)
  have b : C.Full w Z := by
    refine ⟨(s.shift _).lin s _ _,fun t => ?_⟩
    rw [show Z = (Y.shift (n*P)).lin Y 1 (-1) from rfl,C.op_lin,C.op_shift,
      e (t+n*P),e t,p t]
    simp only [Jet.lin,Jet.shift]; ring
  have u : (Y.shift (n*P)).data 0 = Y.data 0 := by
    change Y.data (0+n*P) = _
    rw [zero_add,k]
  have a : Z.data 0 = 0 := by
    unfold Z;rw [Jet.data_lin,u,one_smul,neg_one_smul,add_neg_cancel]
  intro t
  have v : 1*Y.f (t+n*P)+(-1)*Y.f t = 0 := congrArg Prod.fst (b.zero a t)
  rw [one_mul,neg_one_mul] at v
  exact sub_eq_zero.mp v

theorem Eigen.no_chain {f : Space (n*P)} (e : C.Eigen w f) (h : 0 < n)
    (a : -(1/4) < w.re) (y : Space (n*P)) : ¬ C.Operator y (f + w • y) := by
  intro m
  obtain ⟨U,k,_⟩ := operator_iff.mp m
  obtain ⟨Z,s,p,v,d⟩ := e.classical
  let V := C.ivp w Z.f (U 0)
  have b := C.response_interior w (U 0) s.smooth.cf d
  have g := b.equality k.toInterior (C.ivp_zero w (U 0) s.smooth.cf)
  have q : 0 ≤ n*P := mul_nonneg (Nat.cast_nonneg _) C.pos.le
  have r : V.data (n*P) = V.data 0 :=
    (g (right_mem_Icc.mpr q)).trans (k.seam.trans (g (left_mem_Icc.mpr q)).symm)
  have c : V.Smooth := C.ivp_smooth _ _ s.smooth.cf
  have t : ∀ x, C.op V x = w*V.f x+Z.f x := C.ivp_op _ _ _
  exact s.no_chain h a p v c (response_periodic p c t r) t

end Cell

end

section

open Periodic

namespace Cell
variable {P L : ℝ} {C : Cell P} {f g : Space L}

theorem Operator.scale (r : C.Operator f g) (a : ℂ) : C.Operator (a • f) (a • g) := by
  obtain ⟨U,b,d⟩ := r
  refine ⟨_,b.smul a,?_⟩
  filter_upwards [Lp.coeFn_smul a f,d] with t h v
  rw [h,Pi.smul_apply,v]
  rfl

theorem Operator.add {u v : Space L} (r : C.Operator f g) (s : C.Operator u v) :
    C.Operator (f+u) (g+v) := by
  obtain ⟨U,b,d⟩ := r
  obtain ⟨V,c,e⟩ := s
  refine ⟨_,b.add c,?_⟩
  filter_upwards [Lp.coeFn_add f u,d,e] with t h v w
  rw [h,Pi.add_apply,v,w]
  rfl

end Cell

/-- m geometric periods contain 2m coefficient cells. -/
abbrev length (P : ℝ) (m : ℕ) := ((2*m:ℕ):ℝ) * P
abbrev Cover (P : ℝ) (m : ℕ) := Space (length P m)

namespace Profile
variable {P : ℝ} (Q : Profile P) {m : ℕ}

def rotation (m : ℕ) : Cover P m := Periodic.read (length P m) Q.cell.rotation_smooth.cf

theorem rotation_ae (m : ℕ) :
    ⇑(Q.rotation m) =ᵐ[Periodic.measure (length P m)] Q.cell.rotation.f := read_ae _

theorem rotation_eigen (h : 0 < m) : Q.cell.Eigen 0 (Q.rotation m) := by
  obtain ⟨x,_,v⟩ := Q.cell.neutral.1.nz
  exact Q.cell.rotation_full.eigen (Q.cell.rotation_period.nat_mul (2*m)) (by omega) ⟨x,v⟩

theorem nullspace (h : 0 < m) (f : Cover P m) :
    Q.cell.Operator f 0 ↔ ∃ a : ℂ, f = a • Q.rotation m := by
  constructor
  · intro b
    by_cases e : f = 0
    · exact ⟨0,by rw [zero_smul,e]⟩
    have n : Q.cell.Eigen 0 f := ⟨e,by rw [zero_smul];exact b⟩
    obtain ⟨X,s,p,_,k⟩ := n.classical
    refine ⟨X.y 0,Lp.ext ?_⟩
    filter_upwards [k,Q.rotation_ae m,Lp.coeFn_smul (X.y 0) (Q.rotation m)] with t a u v
    rw [v,Pi.smul_apply,a,u,smul_eq_mul]
    exact Q.kernel (by omega) s p t
  · rintro ⟨a,rfl⟩
    have k := (Q.rotation_eigen h).2.scale a
    simpa only [zero_smul,smul_zero] using k

theorem semisimple (h : 0 < m) (f g : Cover P m)
    (e : Q.cell.Operator f 0) (b : Q.cell.Operator g f) : f = 0 := by
  by_contra n
  have a : Q.cell.Eigen 0 f := ⟨n,by rw [zero_smul]; exact e⟩
  exact a.no_chain (by omega) (by norm_num) g (by rw [zero_smul,add_zero];exact b)

end Profile

end

section

open Real Cyclic
namespace Profile
variable {P : ℝ} (Q : Profile P)

def spectralRates (m : ℕ) : Set ℝ :=
  {x | ∃ w : ℂ, w ∈ Q.cell.spectrum (length P m) ∧ w ≠ 0 ∧ w.re = x}

def spectralGap (m : ℕ) := -sSup (Q.spectralRates m)

theorem rates_eq {m : ℕ} (h : 0 < m) : Q.spectralRates m = Q.rates m := by
  unfold spectralRates rates length
  simp only [Q.cell.spectrum_iff (by omega : 0 < 2*m)]

theorem gap_eq {m : ℕ} (h : 0 < m) : Q.spectralGap m = Q.gap m := by
  rw [spectralGap,Q.rates_eq h,gap]

theorem spectral_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 0 < m → c/(m:ℝ)^2 ≤ Q.spectralGap m := by
  obtain ⟨c,p,h⟩ := Q.gap_lower
  exact ⟨c,p,fun m hm => (h m hm).trans_eq (Q.gap_eq hm).symm⟩

theorem spectral_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 0 < m → ∀ w ∈ Q.cell.spectrum (length P m),
      w ≠ 0 → w.re ≤ - (c/(m:ℝ)^2) := by
  obtain ⟨c,p,h⟩ := Q.uniform
  exact ⟨c,p,fun m hm w hw a =>
    le_neg.mp (h m hm w ((Q.cell.spectrum_iff (by omega : 0 < 2*m) w).mp hw) a)⟩

theorem spectral_maximum : ∀ᶠ m : ℕ in atTop,
    IsGreatest (Q.spectralRates m) (Q.band (first m)) ∧
    Q.spectralGap m = Q.factor (first m) * (2*sin (π/(2*m)))^2 := by
  filter_upwards [eventually_gt_atTop (0:ℕ),Q.maximum,Q.gap_formula] with m h a e
  refine ⟨by rw [Q.rates_eq h]; exact a,?_⟩
  rw [Q.gap_eq h,e,width,first,chord (theta_pos h).le (theta_le h),theta]
  rw [show π / (m:ℝ) / 2 = π / (2*m) by ring]

theorem spectral_limit :
    Tendsto (fun m : ℕ => (m:ℝ)^2 * Q.spectralGap m) atTop (𝓝 (π^2 * Q.diffusion)) := by
  apply Q.sharp.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m h
  rw [Q.gap_eq h]

end Profile

end

end LemniscateSpectrum
