import SolitonClassification.ArcSigned
import SolitonClassification.ArcSamples

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Marked
variable {m : Marked} (i : Direction) {t s : ℝ}

/-- Values to be maximized, in each of the four choices of signs. -/
def score (p : Signature) (t : ℝ) : Quad :=
  ![hand i*p 1,hand i*(way i*route p t .k),way i*tangential p t,
    hand i*(way i*normal p t)]

def reading (m : Marked) (s : ℝ) : Quad :=
  ![m.rot,m.curve.k s,m.along s,m.across s]

theorem score_expr (a : m.Anchored) (t : ℝ) :
    score i m.signature t=
      ![hand i*m.rot,hand i*(way i*m.curve.k t),way i*m.along t,
        hand i*(way i*m.across t)] := by
  unfold score tangential normal
  rw [from_anchor a]
  simp [signature,physical,along,across,ax,ay,a.scale]

theorem score_same (a : m.Anchored) (h : m.triple s=m.triple t) :
    score i m.signature s=score i m.signature t := by
  have k : m.curve.k s=m.curve.k t := congrArg Prod.fst h
  have u : m.along s=m.along t := congrArg (fun z => z.2.1) h
  have w : m.across s=m.across t := congrArg (fun z => z.2.2) h
  rw [score_expr i a,score_expr i a,k,u,w]

theorem score_reading (a : m.Anchored) (t : ℝ) :
    score i m.signature (way i*t)=reading (signed i m) t := by
  rw [score_expr i a,reading,signed_along,signed_across]
  rfl

theorem reading_shift (m : Marked) (s : ℝ) :
    reading m s=cut (m.shift s one_pos).signature := by
  change _= ![m.rot/1^4,m.curve.k (old s 1 0)/1,m.along s/1^3,m.across s/1^3]
  simp only [reading,zero_old,one_pow,div_one]

theorem reading_above (h : m.TopAt s) (t : ℝ) :
    Above (reading m s) (reading m t) := ⟨rfl,h t⟩

theorem top_winner (a : m.Anchored) (h : (signed i m).TopAt s) :
    Winner m.signature (score i m.signature) (cut ((signed i m).shift s one_pos).signature) := by
  rw [←reading_shift]
  constructor
  · have v : hand i*m.curve.v (way i*s)=0 := (signed i m).top_stationary h
    obtain ⟨t,g,e⟩ := sample_peak a ((mul_eq_zero.mp v).resolve_left (sign_ne _))
    exact ⟨t,g,(score_same i a e).symm.trans (score_reading i a s)⟩
  · intro t _
    have f := score_reading i a (way i*t)
    rw [twice] at f
    rw [f]
    exact reading_above h _

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.score_reading
#print axioms ClosedSimilarity.ShapeMoments.Shooting.top_winner
