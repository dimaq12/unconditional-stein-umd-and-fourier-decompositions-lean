import SteinAndFourier.Endpoint
import SteinAndFourier.CircleLine

/-!
# The endpoint estimates on the line
-/

namespace SteinAndFourier

/-- The lower `ℓ^{p'} (L^p)` decomposition for scalar functions on the line, `1 < p < 2`. -/
theorem lowerLine_endpoint {p : ℝ} (hp1 : 1 < p) (hp : p < 2) :
    LowerLine (p / (p - 1)) p ℂ (endpointConst p) :=
  lowerLine_of_lowerCircle hp1 (div_pos (by linarith) (by linarith)) (lowerCircle_endpoint hp1 hp)

/-- The upper `ℓ^p (L^{p'})` decomposition for scalar functions on the line, `1 < p < 2`. -/
theorem upperLine_endpoint {p : ℝ} (hp1 : 1 < p) (hp : p < 2) :
    UpperLine p (p / (p - 1)) ℂ (endpointConst p) :=
  upperLine_of_upperCircle ((one_lt_div (by linarith)).mpr (by linarith)) (by linarith)
    (upperCircle_endpoint hp1 hp)

end SteinAndFourier
