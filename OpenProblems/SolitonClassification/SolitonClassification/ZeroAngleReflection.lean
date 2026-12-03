import SolitonClassification.AxisReturnCertificate

noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle
open Set SolitonClassification.Rotating
set_option backward.isDefEq.respectTransparency false

def reverseState (z : State) : State := ![-z 0,z 1,-z 2,-z 3,z 4,z 5]
def reverseSeed (u : Triple) : Triple :=
  ![rotatingP (seed u) (u 2),-rotatingK (seed u) (u 2),u 2]

private theorem odd_clip (r x : ℝ) (hr : 0≤r) : clipScalar r (-x)= -clipScalar r x := by
  unfold clipScalar;simp only [min_def,max_def];split_ifs <;> linarith

private theorem reverse_field (z : State) : clippedField (reverseState z)= -reverseState (clippedField z) := by
  have cf : clipState (reverseState z)=reverseState (clipState z) := by
    ext i;fin_cases i <;> simp [reverseState,clipState,clippingRadius] <;> apply odd_clip <;> norm_num
  unfold clippedField;rw [cf]
  ext i
  fin_cases i <;> simp [reverseState,SolitonClassification.Rotating.field]
  ring

theorem reverse_trajectory (a : State) (L t : ℝ) :
    rotatingTrajectory (reverseState (rotatingTrajectory a L)) t=reverseState (rotatingTrajectory a (L-t)) := by
  have h (s : ℝ) : HasDerivAt (fun u => rotatingTrajectory a (L-u)) (-(clippedField (rotatingTrajectory a (L-s)))) s := by
    simpa only [Function.comp_def,neg_one_smul] using
      (rotatingTrajectory_derivative a (L-s)).scomp s ((hasDerivAt_id s).const_sub L)
  have d (s : ℝ) : HasDerivAt (fun u => reverseState (rotatingTrajectory a (L-u)))
      (clippedField (reverseState (rotatingTrajectory a (L-s)))) s := by
    rw [reverse_field]
    have H := hasDerivAt_pi.mp (h s)
    apply hasDerivAt_pi.mpr;intro i;fin_cases i
    · simpa [reverseState,Pi.neg_def] using (H 0).neg
    · simpa [reverseState,Pi.neg_def] using H 1
    · simpa [reverseState,Pi.neg_def] using (H 2).neg
    · simpa [reverseState,Pi.neg_def] using (H 3).neg
    · simpa [reverseState,Pi.neg_def] using H 4
    · simpa [reverseState,Pi.neg_def] using H 5
  have eqn := supportFlow_unique 1 (by norm_num)
    (x:=fun s => reverseState (rotatingTrajectory a (L-s))) (a:=reverseState (rotatingTrajectory a L))
    (by simp) (fun s => by simpa only [signedClippedField,one_smul] using d s)
  exact (congrFun eqn t).symm

private theorem reverse_initial {u : Triple} (hz : residual 0 u=0) :
    reverseState (rotatingTrajectory (seed u) (u 2))=seed (reverseSeed u) := by
  let z := rotatingTrajectory (seed u) (u 2)
  have h1 : 8*z 1=0 := congrFun hz 0
  have h3 : z 3=0 := congrFun hz 1
  have h5 : z 5-0=0 := congrFun hz 2
  have h4 : z 4=0 := rotatingTrajectory_parameter_constant (seed u) (u 2)
  have e : z 1=0 := by linarith
  have e5 : z 5=0 := by linarith
  change reverseState z= ![-z 0,0,-z 2,0,0,0]
  ext i;fin_cases i <;> simp [reverseState,e,h3,h4,e5]

theorem reverse_at_zero {u : Triple} (hz : residual 0 u=0) (s : ℝ) :
    rotatingTrajectory (seed (reverseSeed u)) s=reverseState (rotatingTrajectory (seed u) (u 2-s)) := by
  rw [← reverse_initial hz];exact reverse_trajectory (seed u) (u 2) s

theorem reverse_zero {u : Triple} (hz : residual 0 u=0) : residual 0 (reverseSeed u)=0 := by
  have h := reverse_at_zero hz (u 2)
  rw [sub_self,rotatingTrajectory_zero] at h
  ext i;fin_cases i
  · change 8*rotatingTrajectory (seed (reverseSeed u)) (u 2) 1=0;rw [h];simp [reverseState,seed,start]
  · change rotatingTrajectory (seed (reverseSeed u)) (u 2) 3=0;rw [h];simp [reverseState,seed,start]
  · change rotatingTrajectory (seed (reverseSeed u)) (u 2) 5-0=0;rw [h];simp [reverseState,seed,start]

theorem through_origin_of_reversal {u : Triple} (hz : residual 0 u=0) (hu : reverseSeed u=u) :
    rotatingX (seed u) (u 2/2)=0 ∧ rotatingY (seed u) (u 2/2)=0 := by
  let s := u 2/2
  let z := rotatingTrajectory (seed u) s
  have h := reverse_at_zero hz s
  rw [hu,show u 2-s=s by dsimp [s];ring] at h
  have hp : z 2= -z 2 := congrFun h 2
  have hq : z 3= -z 3 := congrFun h 3
  have p : rotatingP (seed u) s=0 := by change z 2=0;linarith
  have q : rotatingQ (seed u) s=0 := by change z 3=0;linarith
  change rotatingX (seed u) s=0 ∧ rotatingY (seed u) s=0
  simp [rotatingX,rotatingY,profileX,profileY,p,q]

#print axioms reverse_zero
#print axioms through_origin_of_reversal
end ClosedSimilarity.AxisReturn.ZeroAngle
