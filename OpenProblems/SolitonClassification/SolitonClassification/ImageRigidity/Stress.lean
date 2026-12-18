import SolitonClassification.ImageRigidity.Current

/-! # A pointwise stress bound for arbitrary closed profiles -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open ClosedSimilarity.HillReturn
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.ImageRigidity

open Curve
variable {b K M L : ℝ} {c : Curve}

def force (c : Curve) (b s : ℝ) := -(15/8)*(c.normal s + b*c.tangential s)
def stress (c : Curve) (s : ℝ) := c.k s^4/4 + c.v s^2

structure Control (c : Curve) (b K : ℝ) : Prop where
  positive : 1 ≤ K
  rotation : |b| ≤ K
  normal : ∀ s, |c.normal s| ≤ K
  linear : ∀ s, |c.normal s-b*c.tangential s| ≤ K
  lateral : ∀ s, |c.tangential s+b*c.normal s| ≤ K
  load : ∀ s, |force c b s| ≤ 2*K

theorem control {R : ℝ} (h : c.Profile b) (p : 1 ≤ R) (m : ∀ s, radius c s ≤ R^2) :
    Control c b (R*(1+|b|)) := by
  have a (s) : |c.normal s| ≤ R ∧ |c.tangential s| ≤ R :=
    square_le (by rw [radius_id h]; exact m s) (by linarith)
  have g : 0 ≤ |b| := abs_nonneg b
  have d : R ≤ R*(1+|b|) := by nlinarith
  have u {x y : ℝ} (e : |x| ≤ R) (q : |y| ≤ R) : |x|+|b*y| ≤ R*(1+|b|) := by
    rw [abs_mul];linarith [mul_le_mul_of_nonneg_left q g]
  refine ⟨by linarith,by nlinarith,fun s => (a s).1.trans d,
    fun s => (abs_sub _ _).trans (u (a s).1 (a s).2),
    fun s => (abs_add_le _ _).trans (u (a s).2 (a s).1),?_⟩
  intro s
  have i := (abs_add_le _ _).trans (u (a s).1 (a s).2)
  rw [force,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 15/8)]
  linarith

theorem stress_deriv (h : c.Profile b) (s) :
    HasDerivAt (stress c) (2*c.v s*force c b s) s := by
  apply ((((h.dk s).pow 4).div_const 4).add ((h.equation s).pow 2)).congr_deriv
  unfold force
  ring

structure Level (c : Curve) (M : ℝ) : Prop where
  one : 1 ≤ M
  bounds : ∀ s, stress c s ≤ M^2

theorem stress_peak (h : c.Profile b) (p : c.closes) :
    ∃ M s, Level c M ∧ M^2 = 1+stress c s := by
  obtain ⟨L,l,e⟩ := p
  obtain ⟨j,y,_⟩ := repeated h e
  have u : Function.Periodic (stress c) L := fun s => by simp only [stress,j s,y s]
  obtain ⟨s,a⟩ := peak (continuous_iff_continuousAt.mpr
    (fun s => (stress_deriv h s).continuousAt)) u l
  have g : 0 ≤ stress c s := by unfold stress;positivity
  have r := Real.sq_sqrt (by linarith : 0 ≤ 1+stress c s)
  refine ⟨_,s,⟨?_,fun x => ?_⟩,r⟩
  · nlinarith [Real.sqrt_nonneg (1+stress c s)]
  · linarith [a x]

theorem Level.small (a : Level c M) (s) :
    |c.v s| ≤ M ∧ c.k s^2 ≤ 2*M ∧ |c.k s| ≤ 2*M := by
  have h := a.bounds s
  have m := a.one
  unfold stress at h
  have v : |c.v s| ≤ M := by nlinarith [sq_abs (c.v s),sq_nonneg (c.k s^2)]
  have k : c.k s^2 ≤ 2*M := by nlinarith [sq_nonneg (c.v s)]
  exact ⟨v,k,by nlinarith [sq_abs (c.k s)]⟩

end ClosedSimilarity.ImageRigidity

namespace ClosedSimilarity.ImageRigidity

open Curve
variable {b K M L : ℝ} {c : Curve}

def correction (c : Curve) (b M s : ℝ) :=
  4*M*current c b s + c.k s*c.v s
def test (c : Curve) (b K M s : ℝ) :=
  100*K*stress c s + correction c b M s

theorem Control.current_le (u : Control c b K) (a : Level c M) (s) :
    |current c b s| ≤ 4*K*M := by
  have m := a.one
  have p := u.positive
  obtain ⟨v,q,k⟩ := a.small s
  rw [current]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_div,abs_mul _ (c.v s),abs_mul _ (c.k s^2),abs_mul b (c.k s),abs_of_nonneg (sq_nonneg (c.k s)),abs_of_pos (two_pos : (0:ℝ)<2)]
  linarith [mul_le_mul (u.linear s) v (abs_nonneg _) (by linarith),
    mul_le_mul (u.lateral s) q (sq_nonneg _) (by linarith),
    mul_le_mul u.rotation k (abs_nonneg _) (by linarith)]

theorem Control.correction_le (u : Control c b K) (a : Level c M) (s) :
    |correction c b M s| ≤ 18*K*M^2 := by
  have m := a.one
  have p := u.positive
  obtain ⟨v,_,k⟩ := a.small s
  rw [correction]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (c.k s) (c.v s),abs_of_pos (by linarith : 0 < 4*M)]
  linarith [mul_le_mul_of_nonneg_left (u.current_le a s) (by linarith : 0 ≤ 4*M),
    mul_le_mul k v (abs_nonneg _) (by linarith),
    mul_le_mul_of_nonneg_right p (sq_nonneg M)]

def costRate (c : Curve) (b K M s : ℝ) :=
  100*K*(2*c.v s*force c b s) + (4*M*density c b s +
    (c.v s^2 - c.k s^4/2 + c.k s*force c b s))

theorem test_deriv (h : c.Profile b) (K M s) :
    HasDerivAt (test c b K M) (costRate c b K M s) s := by
  apply (((stress_deriv h s).const_mul (100*K)).add
    (((current_deriv h s).const_mul (4*M)).add ((h.dk s).mul (h.equation s)))).congr_deriv
  unfold costRate force
  ring

theorem test_peak (h : c.Profile b) (p : c.closes) (K M : ℝ) :
    ∃ s, costRate c b K M s = 0 ∧ ∀ t, test c b K M t ≤ test c b K M s := by
  obtain ⟨L,l,e⟩ := p
  obtain ⟨j,y,_⟩ := repeated h e
  have u : Function.Periodic (test c b K M) L := fun s => by
    simp only [test,correction,stress,j s,y s,current_period h e s]
  obtain ⟨s,v⟩ := peak (continuous_iff_continuousAt.mpr
    (fun s => (test_deriv h K M s).continuousAt)) u l
  have z : IsLocalMax (test c b K M) s := Eventually.of_forall v
  exact ⟨s,z.hasDerivAt_eq_zero (test_deriv h K M s),v⟩

end ClosedSimilarity.ImageRigidity

namespace ClosedSimilarity.ImageRigidity

open Curve
variable {b K M L : ℝ} {c : Curve}

theorem Control.deriv_lower (u : Control c b K) (a : Level c M) (s) :
    stress c s - 412*K^2*M ≤ costRate c b K M s := by
  have m := a.one
  have p := u.positive
  obtain ⟨v,q,k⟩ := a.small s
  have n : c.normal s ^ 2 ≤ K^2 := by
    nlinarith [u.normal s,sq_abs (c.normal s),abs_nonneg (c.normal s)]
  have d : c.k s^2/2 - 2*K^2 ≤ density c b s := by
    unfold density
    nlinarith [sq_nonneg (b*c.tangential s),sq_nonneg K]
  have j : -(M*(2*K)) ≤ c.v s*force c b s :=
    (abs_le.mp ((abs_mul _ _).trans_le
      (mul_le_mul v (u.load s) (abs_nonneg _) (by linarith)))).1
  have l : -(2*M*(2*K)) ≤ c.k s*force c b s :=
    (abs_le.mp ((abs_mul _ _).trans_le
      (mul_le_mul k (u.load s) (abs_nonneg _) (by linarith)))).1
  have r : K ≤ K^2 := by nlinarith
  unfold stress costRate
  linarith [mul_le_mul_of_nonneg_left d (by linarith : 0 ≤ 4*M),
    mul_le_mul_of_nonneg_left j (by linarith : 0 ≤ 200*K),
    mul_le_mul_of_nonneg_left r (by linarith : 0 ≤ M),
    mul_le_mul_of_nonneg_left q (sq_nonneg (c.k s)),sq_nonneg (c.k s^2)]

/-- Pointwise stress bound with no dependence on length or degree. -/
theorem uniform_level (h : c.Profile b) (p : c.closes) (u : Control c b K) :
    ∃ M, Level c M ∧ M ≤ 1000*K^2 := by
  obtain ⟨M,t,a,j⟩ := stress_peak h p
  obtain ⟨s,z,w⟩ := test_peak h p K M
  have r := u.positive
  have m := a.one
  have e : stress c s ≤ 412*K^2*M := by linarith [u.deriv_lower a s]
  have i := w t
  unfold test at i
  have d : 64*M^2 ≤ 100*(1+stress c s) := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < K)
    linarith [(abs_le.mp (u.correction_le a t)).1,(abs_le.mp (u.correction_le a s)).2,
      congrArg (fun x => K*x) j]
  have g : 1 ≤ K^2*M := one_le_mul_of_one_le_of_one_le (by nlinarith) m
  refine ⟨M,a,?_⟩
  apply le_of_mul_le_mul_right _ (by linarith : 0 < M)
  linarith

theorem jet_bounds {R : ℝ} (h : c.Profile b) (p : c.closes)
    (u : 1 ≤ R) (m : ∀ s, radius c s ≤ R^2) (s) :
    |c.v s| ≤ 1000*(R*(1+|b|))^2 ∧ c.k s^2 ≤ 2000*(R*(1+|b|))^2 := by
  obtain ⟨_,a,e⟩ := uniform_level h p (control h u m)
  obtain ⟨v,q,_⟩ := a.small s
  exact ⟨v.trans e,by linarith⟩

end ClosedSimilarity.ImageRigidity

#print axioms ClosedSimilarity.ImageRigidity.control
#print axioms ClosedSimilarity.ImageRigidity.stress_peak
#print axioms ClosedSimilarity.ImageRigidity.Level.small
#print axioms ClosedSimilarity.ImageRigidity.test_peak
#print axioms ClosedSimilarity.ImageRigidity.uniform_level
#print axioms ClosedSimilarity.ImageRigidity.jet_bounds
