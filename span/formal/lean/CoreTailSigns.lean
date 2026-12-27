import CoreTailPoly

/-! Exact one-sided signs by Taylor expansion in the distances to the
frequency and site endpoints. -/
noncomputable section
namespace ResetSpanCheck.TinyRule

set_option maxHeartbeats 3000000 in
theorem lower2 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 < q₂ (947/1000 + u) (1180/1000 - t) := by
  have c2 : 0 < 2*u + (447/500) := by
    positivity
  have c1 : 0 < 16*u^2 + (1948/125)*u + (173069/62500) := by
    positivity
  have c0 : 0 < 16*u^3 + (2322/125)*u^2 + (295057/62500)*u + (476853/62500000) := by
    positivity
  have E : q₂ (947/1000 + u) (1180/1000 - t) =
       (2*u + (447/500))*t^2 +
       (16*u^2 + (1948/125)*u + (173069/62500))*t +
       (16*u^3 + (2322/125)*u^2 + (295057/62500)*u + (476853/62500000)) := by
    unfold q₂
    ring
  rw [E]
  positivity

set_option maxHeartbeats 3000000 in
theorem upper2 {u t : ℝ} (hu : 0 ≤ u) (us : u ≤ 3/1000) (ht : 0 ≤ t) :
    0 < q₂ (950/1000 - u) (4320/1000 + t) := by
  have c2 : 0 < (-2/1)*u + (9/10) := by
    linarith only [pow_le_pow_left₀ hu us 1]
  have c1 : 0 < (-16/1)*u^2 + (78/25)*u + (709/250) := by
    linarith only [pow_le_pow_left₀ hu us 2, pow_nonneg hu 1]
  have c0 : 0 < (-16/1)*u^3 + (-788/25)*u^2 + (15427/625)*u + (667/12500) := by
    linarith only [pow_le_pow_left₀ hu us 3, pow_le_pow_left₀ hu us 2, pow_nonneg hu 1]
  have E : q₂ (950/1000 - u) (4320/1000 + t) =
       ((-2/1)*u + (9/10))*t^2 +
       ((-16/1)*u^2 + (78/25)*u + (709/250))*t +
       ((-16/1)*u^3 + (-788/25)*u^2 + (15427/625)*u + (667/12500)) := by
    unfold q₂
    ring
  rw [E]
  positivity

set_option maxHeartbeats 3000000 in
theorem lower3 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 < - q₃ (976/1000 + u) (900/1000 - t) := by
  have c3 : 0 < 32*u^3 + (5712/125)*u^2 + (339864/15625)*u + (4787511/1953125) := by
    positivity
  have c2 : 0 < 576*u^4 + (150288/125)*u^3 + (13841304/15625)*u^2 + (512832192/1953125)*u + (10288701387/488281250) := by
    positivity
  have c1 : 0 < 2304*u^5 + (154368/25)*u^4 + (19289112/3125)*u^3 + (1102875204/390625)*u^2 + (28036490634/48828125)*u + (4271954667237/122070312500) := by
    positivity
  have c0 : 0 < 1536*u^6 + (577152/125)*u^5 + (16425072/3125)*u^4 + (1089732012/390625)*u^3 + (32987199798/48828125)*u^2 + (1693031847012/30517578125)*u + (368251012377/30517578125000) := by
    positivity
  have E : - q₃ (976/1000 + u) (900/1000 - t) =
       (32*u^3 + (5712/125)*u^2 + (339864/15625)*u + (4787511/1953125))*t^3 +
       (576*u^4 + (150288/125)*u^3 + (13841304/15625)*u^2 + (512832192/1953125)*u + (10288701387/488281250))*t^2 +
       (2304*u^5 + (154368/25)*u^4 + (19289112/3125)*u^3 + (1102875204/390625)*u^2 + (28036490634/48828125)*u + (4271954667237/122070312500))*t +
       (1536*u^6 + (577152/125)*u^5 + (16425072/3125)*u^4 + (1089732012/390625)*u^3 + (32987199798/48828125)*u^2 + (1693031847012/30517578125)*u + (368251012377/30517578125000)) := by
    unfold q₃
    ring
  rw [E]
  positivity

set_option maxHeartbeats 3000000 in
theorem upper3 {u t : ℝ} (hu : 0 ≤ u) (us : u ≤ 5/1000) (ht : 0 ≤ t) :
    0 < q₃ (981/1000 - u) (7370/1000 + t) := by
  have c3 : 0 < (-32/1)*u^3 + (5772/125)*u^2 + (-694083/31250)*u + (80034641/31250000) := by
    linarith only [pow_le_pow_left₀ hu us 3, pow_nonneg hu 2, pow_le_pow_left₀ hu us 1]
  have c2 : 0 < (-576/1)*u^4 + (74088/125)*u^3 + (-120129/15625)*u^2 + (-2493591489/15625000)*u + (213318036183/7812500000) := by
    linarith only [pow_le_pow_left₀ hu us 4, pow_nonneg hu 3, pow_le_pow_left₀ hu us 2, pow_le_pow_left₀ hu us 1]
  have c1 : 0 < (-2304/1)*u^5 + (-30528/25)*u^4 + (16848906/3125)*u^3 + (-37268943/12500)*u^2 + (189522586041/1562500000)*u + (543985597496463/7812500000000) := by
    linarith only [pow_le_pow_left₀ hu us 5, pow_le_pow_left₀ hu us 4, pow_nonneg hu 3, pow_le_pow_left₀ hu us 2, pow_nonneg hu 1]
  have c0 : 0 < (-1536/1)*u^6 + (-1280448/125)*u^5 + (33872508/3125)*u^4 + (3360909319/781250)*u^3 + (-5609747210673/781250000)*u^2 + (5907267316604511/3906250000000)*u + (831473166087911/976562500000000) := by
    linarith only [pow_le_pow_left₀ hu us 6, pow_le_pow_left₀ hu us 5, pow_nonneg hu 4, pow_nonneg hu 3, pow_le_pow_left₀ hu us 2, pow_nonneg hu 1]
  have E : q₃ (981/1000 - u) (7370/1000 + t) =
       ((-32/1)*u^3 + (5772/125)*u^2 + (-694083/31250)*u + (80034641/31250000))*t^3 +
       ((-576/1)*u^4 + (74088/125)*u^3 + (-120129/15625)*u^2 + (-2493591489/15625000)*u + (213318036183/7812500000))*t^2 +
       ((-2304/1)*u^5 + (-30528/25)*u^4 + (16848906/3125)*u^3 + (-37268943/12500)*u^2 + (189522586041/1562500000)*u + (543985597496463/7812500000000))*t +
       ((-1536/1)*u^6 + (-1280448/125)*u^5 + (33872508/3125)*u^4 + (3360909319/781250)*u^3 + (-5609747210673/781250000)*u^2 + (5907267316604511/3906250000000)*u + (831473166087911/976562500000000)) := by
    unfold q₃
    ring
  rw [E]
  positivity

end ResetSpanCheck.TinyRule
