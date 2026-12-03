import SolitonClassification.MirrorAxisCollision
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Round

noncomputable section
open Complex Set ClosedSimilarity.SixfoldSector
namespace ClosedSimilarity.SeamAnnulus

theorem phase_dist_le (a b : ℝ) : dist (phase a) (phase b)≤|a-b| := by
  have norm1 : ‖phase b‖=1 := Complex.norm_exp_ofReal_mul_I b
  rw [dist_eq_norm,show phase a-phase b=(phase (a-b)-1)*phase b by
    rw [sub_mul,←phase_add,sub_add_cancel,one_mul],norm_mul,norm1,mul_one]
  simpa only [phase,mul_comm Complex.I,Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=a-b))

theorem phase_of_same_radius {u w : ℂ} (hr : ‖w‖=‖u‖) :
    ∃θ : ℝ,w=phase θ*u := by
  refine ⟨w.arg-u.arg,?_⟩
  calc w=(‖u‖:ℂ)*phase w.arg := by rw [←hr];exact (Complex.norm_mul_exp_arg_mul_I _).symm
    _=phase (w.arg-u.arg)*((‖u‖:ℂ)*phase u.arg) := by
      rw [show phase w.arg=phase (w.arg-u.arg)*phase u.arg by rw [←phase_add,sub_add_cancel]]
      ring
    _=phase (w.arg-u.arg)*u := by rw [show (‖u‖:ℂ)*phase u.arg=u from Complex.norm_mul_exp_arg_mul_I _]

/-- The error is a Euclidean chord, bounded by the shorter arc to a nearest grid angle. -/
theorem equispaced_circle_approx (q : ℕ) (hq : 0<q) (u w : ℂ) (hr : ‖w‖=‖u‖) :
    ∃j : Fin q,dist w (phase ((j.val:ℝ)*(2*Real.pi/q))*u)≤Real.pi*‖u‖/q := by
  have qq : 0<(q:ℝ) := by exact_mod_cast hq
  let D:=2*Real.pi/q
  have dp : 0<D := div_pos Real.two_pi_pos qq
  obtain ⟨θ,eq⟩:=phase_of_same_radius hr
  let n:=round (θ/D)
  have nr : |θ/D-(n:ℝ)|≤1/2 := abs_sub_round _
  have angle : |θ-(n:ℝ)*D|≤D/2 := by
    rw [show θ-(n:ℝ)*D=(θ/D-(n:ℝ))*D by field_simp,abs_mul,abs_of_pos dp]
    linarith [mul_le_mul_of_nonneg_right nr dp.le]
  let r:=n%(q:ℤ)
  have nq : (0:ℤ)<q := by exact_mod_cast hq
  have lr : 0≤r := Int.emod_nonneg _ nq.ne'
  have ur : r<(q:ℤ) := Int.emod_lt_of_pos _ nq
  let j : Fin q:=⟨r.toNat,by omega⟩
  have jr : (j.val:ℤ)=r := Int.toNat_of_nonneg lr
  have split : n=(j.val:ℤ)+(n/(q:ℤ))*(q:ℤ) := by rw [jr];exact (Int.emod_add_ediv_mul n q).symm
  have spl : (n:ℝ)=(j.val:ℝ)+((n/(q:ℤ):ℤ):ℝ)*(q:ℝ) := by exact_mod_cast split
  have turn : phase ((n:ℝ)*D)=phase ((j.val:ℝ)*D) := by
    have e : (n:ℝ)*D=(j.val:ℝ)*D+((n/(q:ℤ):ℤ):ℝ)*(2*Real.pi) := by
      rw [spl];dsimp only [D];field_simp
    rw [e,phase_full_turn]
  refine ⟨j,?_⟩
  change dist w (phase ((j.val:ℝ)*D)*u)≤_
  rw [eq,←turn,dist_eq_norm,←sub_mul,norm_mul]
  have d:= (phase_dist_le θ ((n:ℝ)*D)).trans angle
  rw [dist_eq_norm] at d
  calc ‖phase θ-phase ((n:ℝ)*D)‖*‖u‖≤(D/2)*‖u‖ :=
      mul_le_mul_of_nonneg_right d (norm_nonneg _)
    _=Real.pi*‖u‖/q := by dsimp [D];ring

end ClosedSimilarity.SeamAnnulus
#print axioms ClosedSimilarity.SeamAnnulus.equispaced_circle_approx
