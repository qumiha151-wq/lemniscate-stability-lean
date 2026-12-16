import SolitonClassification.MomentFrame

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Marked

def FlatBend (m : Marked) := ∀ s, m.curve.k s=m.curve.k 0
def Reduced (m : Marked) := m.FlatBend → m.rot=0

variable {m n : Marked}

theorem same_across (h : m.curve.k=n.curve.k) : m.across=n.across := by
  have v : m.curve.v=n.curve.v := by
    funext t
    have d := m.curve.dk t
    rw [h] at d
    exact d.unique (n.curve.dk t)
  have w : m.curve.w=n.curve.w := by
    funext t
    have d := m.curve.dv t
    rw [v] at d
    exact d.unique (n.curve.dv t)
  funext s
  rw [←neg_inj,←m.flux,←n.flux,ClosedUnitFrenetCurve.force,ClosedUnitFrenetCurve.force,h,w]

theorem same_drift (h : m.curve.k=n.curve.k) (t : ℝ) :
    m.along t-n.along t = m.along 0-n.along 0+(m.dil-n.dil)*t := by
  let f := fun u => m.along u-n.along u-(m.dil-n.dil)*u
  have d (s) : HasDerivAt f 0 s := by
    apply (((m.along_rate s).sub (n.along_rate s)).sub
      ((hasDerivAt_id' s).const_mul (m.dil-n.dil))).congr_deriv
    rw [h,same_across h]
    ring
  have a := is_const_of_deriv_eq_zero
    (show Differentiable ℝ f from fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  dsimp only [f] at a
  linarith

theorem same_dil (h : m.curve.k=n.curve.k) (e : m.curve.period=n.curve.period) :
    m.dil=n.dil := by
  have g := same_drift h m.curve.period
  have a := m.along_period 0
  have b := n.along_period 0
  rw [zero_add] at a b
  rw [a,e,b] at g
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (m.dil-n.dil)*n.curve.period=0 by linarith)).resolve_right
    n.curve.period_pos.ne')

theorem same_motion (h : m.curve.k=n.curve.k) (a : m.dil=n.dil)
    (c : m.Reduced) (d : n.Reduced) : m.rot=n.rot ∧ m.along=n.along := by
  let k := n.curve.k
  let q := m.along 0-n.along 0
  have v (s) : m.along s-n.along s=q := by
    simpa only [a,sub_self,zero_mul,add_zero] using same_drift h s
  have u (s) : m.rot-n.rot=k s*q := by
    have w := m.across_rate s
    rw [same_across h,h] at w
    rw [←v s]
    dsimp only [k]
    linarith [w.unique (n.across_rate s)]
  have zero : q=0 := by
    by_contra non
    have e : n.FlatBend := fun s => mul_right_cancel₀ non ((u s).symm.trans (u 0))
    have g : m.FlatBend := fun s => by rw [h,e s]
    have p := u 0
    rw [c g,d e,sub_self] at p
    have k0 : n.curve.k 0=0 := (mul_eq_zero.mp p.symm).resolve_right non
    have ident : n.curve.k = fun _ => 0 := funext fun s => (e s).trans k0
    have nz : n.curve.v = fun _ => 0 := by
      funext s
      have y := (n.curve.dk s).deriv
      rw [ident,deriv_const] at y
      exact y.symm
    apply n.curve.no_stationary
    intro s
    have y := (n.curve.dv s).deriv
    rw [nz,deriv_const] at y
    simp [ClosedUnitFrenetCurve.force,ident,y.symm]
  exact ⟨sub_eq_zero.mp (by rw [u 0,zero,mul_zero]),
    funext fun s => sub_eq_zero.mp ((v s).trans zero)⟩

end Marked

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Marked.same_dil
#print axioms ClosedSimilarity.ShapeMoments.Marked.same_motion
