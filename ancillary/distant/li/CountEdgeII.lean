import CountCosts
import PriceII

/-! Direct marked II pair sign. No slack matrix or error charge
    is needed. Each of the two closed intervals includes t = 1/2. -/
noncomputable section
namespace D4
namespace EdgeII
open Short SignCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def price (t : ℝ) :=
  (-4752155175000705/576460752303423488:ℝ)*T 0 (unit 0.514846 t) +
  (2514612490228177/72057594037927936:ℝ)*T 1 (unit 0.514846 t) +
  (6016169228227717/2305843009213693952:ℝ)*T 2 (unit 0.514846 t) +
  (-5429694924425269/9223372036854775808:ℝ)*T 3 (unit 0.514846 t) +
  (-678892697106925/576460752303423488:ℝ)*T 4 (unit 0.514846 t) +
  (-8905488013590537/4611686018427387904:ℝ)*T 5 (unit 0.514846 t) +
  (-1460886087707607/576460752303423488:ℝ)*T 6 (unit 0.514846 t) +
  (-5823731518742267/2305843009213693952:ℝ)*T 7 (unit 0.514846 t) +
  (-2773517240330987/1152921504606846976:ℝ)*T 8 (unit 0.514846 t) +
  (-1134453146122641/576460752303423488:ℝ)*T 9 (unit 0.514846 t) +
  (-6804356682315791/4611686018427387904:ℝ)*T 10 (unit 0.514846 t) +
  (-8655218660052845/9223372036854775808:ℝ)*T 11 (unit 0.514846 t) +
  (-4825804496892081/9223372036854775808:ℝ)*T 12 (unit 0.514846 t) +
  (-8039644013373293/36893488147419103232:ℝ)*T 13 (unit 0.514846 t) +
  (-5347884887824391/73786976294838206464:ℝ)*T 14 (unit 0.514846 t) +
  (-2852502176417057/590295810358705651712:ℝ)*T 15 (unit 0.514846 t) +
  (-294345717919537/295147905179352825856:ℝ)*T 16 (unit 0.514846 t)

def L : ℝ := 4898079813698953/36028797018963968
def η : ℝ := 2660087006773577/19342813113834066795298816
def ζ : ℝ := 404746875406705/1208925819614629174706176
def e₃ : ℝ := 0.00000179764665
def eA : ℝ := 0.0000000871133285
def eB : ℝ := 0.0000000244577281

def toll (t : ℝ) :=
  PriceII.V t + (Marked.M*η + (Marked.M^2-1)*ζ/23 + L/276)

theorem positive : 0 ≤ η+eA ∧ 0 ≤ ζ+eB := by norm_num [η,ζ,eA,eB]

theorem net : Costs.netII ≤ L-92*e₃-276*Marked.M*eA-12*(Marked.M^2-1)*eB := by
  norm_num [L,e₃,eA,eB,Marked.M,Costs.netII]

#print axioms positive
#print axioms net

def left : List ℤ := [1181365702865014035980672604570060811540275022344852707078529619135043854290465790616420395984300287732164913045882507763523, -185767076797790086099748594244239071991494537980196398871768069641728024991202998429780008733495799460894635008000000000000000, 6401472821689278371022846490926410522027536894179590486857371014162150760708752982685813837282925099255808000000000000000000000, 79830442464391114944970258009702725585531773822333579966607901217175458242267673785432417085965811712000000000000000000000000000, 102557130236351716189943347442987731159748432148944233678930789619308103266792717084678034866176000000000000000000000000000000000, -1710320646388733132556146008386722100069255338062562182583357579983515373240875398150062080000000000000000000000000000000000000000, -6735873625276832569144314834953645639374070503697288736184073583263186659741935403008000000000000000000000000000000000000000000000, 2393039956171885878889125522459869877615587033003672088910536742889654851338240000000000000000000000000000000000000000000000000000, 60123245332402305068539178129526477944918941065900108911037751931768930304000000000000000000000000000000000000000000000000000000000, 115673289772433889581491843082539560081258263428855710778213210521600000000000000000000000000000000000000000000000000000000000000000, -11439330527859696167419327464403787114934291226698218322001920000000000000000000000000000000000000000000000000000000000000000000000, -335069142186154586661171521417354428478447210251539185664000000000000000000000000000000000000000000000000000000000000000000000000000, -508386010132584775098726557343471612406958382907392000000000000000000000000000000000000000000000000000000000000000000000000000000000, -317688049062380068918294022787203559768195072000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, -42078680584028934204112985777642668032000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 43548219537892293794397734043648000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 15634372028297587307053056000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

theorem left_ok0 :
    nonnegative (changeVar (-64) (-61) 64 left) = true := by
  decide +kernel

theorem left_ok1 :
    nonnegative (changeVar (-61) (-58) 64 left) = true := by
  decide +kernel

theorem left_ok2 :
    nonnegative (changeVar (-58) (-55) 64 left) = true := by
  decide +kernel

theorem left_ok3 :
    nonnegative (changeVar (-55) (-52) 64 left) = true := by
  decide +kernel

theorem left_ok4 :
    nonnegative (changeVar (-52) (-49) 64 left) = true := by
  decide +kernel

theorem left_ok5 :
    nonnegative (changeVar (-49) (-46) 64 left) = true := by
  decide +kernel

theorem left_ok6 :
    nonnegative (changeVar (-23) (-20) 32 left) = true := by
  decide +kernel

theorem left_ok7 :
    nonnegative (changeVar (-20) (-17) 32 left) = true := by
  decide +kernel

theorem left_ok8 :
    nonnegative (changeVar (-34) (-31) 64 left) = true := by
  decide +kernel

theorem left_ok9 :
    nonnegative (changeVar (-62) (-59) 128 left) = true := by
  decide +kernel

theorem left_ok10 :
    nonnegative (changeVar (-59) (-56) 128 left) = true := by
  decide +kernel

theorem left_ok11 :
    nonnegative (changeVar (-7) (-4) 16 left) = true := by
  decide +kernel

theorem left_ok12 :
    nonnegative (changeVar (-16) (-13) 64 left) = true := by
  decide +kernel

theorem left_ok13 :
    nonnegative (changeVar (-13) (-10) 64 left) = true := by
  decide +kernel

theorem left_ok14 :
    nonnegative (changeVar (-5) (-2) 32 left) = true := by
  decide +kernel

theorem left_ok15 :
    nonnegative (changeVar (-4) (-1) 64 left) = true := by
  decide +kernel

theorem left_ok16 :
    nonnegative (changeVar (-2) (1) 128 left) = true := by
  decide +kernel

theorem left_ok17 :
    nonnegative (changeVar (4) (7) 512 left) = true := by
  decide +kernel

theorem left_ok18 :
    nonnegative (changeVar (7) (10) 512 left) = true := by
  decide +kernel

theorem left_ok19 :
    nonnegative (changeVar (5) (8) 256 left) = true := by
  decide +kernel

theorem left_ok20 :
    nonnegative (changeVar (1) (4) 32 left) = true := by
  decide +kernel

theorem left_ok21 :
    nonnegative (changeVar (4) (7) 32 left) = true := by
  decide +kernel

theorem left_ok22 :
    nonnegative (changeVar (14) (17) 64 left) = true := by
  decide +kernel

theorem left_ok23 :
    nonnegative (changeVar (136) (139) 512 left) = true := by
  decide +kernel

theorem left_ok24 :
    nonnegative (changeVar (139) (142) 512 left) = true := by
  decide +kernel

theorem left_ok25 :
    nonnegative (changeVar (71) (74) 256 left) = true := by
  decide +kernel

theorem left_ok26 :
    nonnegative (changeVar (37) (40) 128 left) = true := by
  decide +kernel

theorem left_ok27 :
    nonnegative (changeVar (5) (8) 16 left) = true := by
  decide +kernel

theorem left_sign {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ 1/2) :
    0 ≤ evalP left x := by
  rcases hi.eq_or_lt with h|h
  · rw [h]
    norm_num [left, evalP]
  clear hi
  by_cases h0 : 64 * x < (-61:ℝ)
  · apply leaf left (-64) (-61) 64 left_ok0 <;> norm_num <;> linarith only [lo, h0]
  by_cases h1 : 64 * x < (-58:ℝ)
  · apply leaf left (-61) (-58) 64 left_ok1 <;> norm_num <;> linarith only [h0, h1]
  by_cases h2 : 64 * x < (-55:ℝ)
  · apply leaf left (-58) (-55) 64 left_ok2 <;> norm_num <;> linarith only [h1, h2]
  by_cases h3 : 64 * x < (-52:ℝ)
  · apply leaf left (-55) (-52) 64 left_ok3 <;> norm_num <;> linarith only [h2, h3]
  by_cases h4 : 64 * x < (-49:ℝ)
  · apply leaf left (-52) (-49) 64 left_ok4 <;> norm_num <;> linarith only [h3, h4]
  by_cases h5 : 64 * x < (-46:ℝ)
  · apply leaf left (-49) (-46) 64 left_ok5 <;> norm_num <;> linarith only [h4, h5]
  by_cases h6 : 32 * x < (-20:ℝ)
  · apply leaf left (-23) (-20) 32 left_ok6 <;> norm_num <;> linarith only [h5, h6]
  by_cases h7 : 32 * x < (-17:ℝ)
  · apply leaf left (-20) (-17) 32 left_ok7 <;> norm_num <;> linarith only [h6, h7]
  by_cases h8 : 64 * x < (-31:ℝ)
  · apply leaf left (-34) (-31) 64 left_ok8 <;> norm_num <;> linarith only [h7, h8]
  by_cases h9 : 128 * x < (-59:ℝ)
  · apply leaf left (-62) (-59) 128 left_ok9 <;> norm_num <;> linarith only [h8, h9]
  by_cases h10 : 128 * x < (-56:ℝ)
  · apply leaf left (-59) (-56) 128 left_ok10 <;> norm_num <;> linarith only [h9, h10]
  by_cases h11 : 16 * x < (-4:ℝ)
  · apply leaf left (-7) (-4) 16 left_ok11 <;> norm_num <;> linarith only [h10, h11]
  by_cases h12 : 64 * x < (-13:ℝ)
  · apply leaf left (-16) (-13) 64 left_ok12 <;> norm_num <;> linarith only [h11, h12]
  by_cases h13 : 64 * x < (-10:ℝ)
  · apply leaf left (-13) (-10) 64 left_ok13 <;> norm_num <;> linarith only [h12, h13]
  by_cases h14 : 32 * x < (-2:ℝ)
  · apply leaf left (-5) (-2) 32 left_ok14 <;> norm_num <;> linarith only [h13, h14]
  by_cases h15 : 64 * x < (-1:ℝ)
  · apply leaf left (-4) (-1) 64 left_ok15 <;> norm_num <;> linarith only [h14, h15]
  by_cases h16 : 128 * x < (1:ℝ)
  · apply leaf left (-2) (1) 128 left_ok16 <;> norm_num <;> linarith only [h15, h16]
  by_cases h17 : 512 * x < (7:ℝ)
  · apply leaf left (4) (7) 512 left_ok17 <;> norm_num <;> linarith only [h16, h17]
  by_cases h18 : 512 * x < (10:ℝ)
  · apply leaf left (7) (10) 512 left_ok18 <;> norm_num <;> linarith only [h17, h18]
  by_cases h19 : 256 * x < (8:ℝ)
  · apply leaf left (5) (8) 256 left_ok19 <;> norm_num <;> linarith only [h18, h19]
  by_cases h20 : 32 * x < (4:ℝ)
  · apply leaf left (1) (4) 32 left_ok20 <;> norm_num <;> linarith only [h19, h20]
  by_cases h21 : 32 * x < (7:ℝ)
  · apply leaf left (4) (7) 32 left_ok21 <;> norm_num <;> linarith only [h20, h21]
  by_cases h22 : 64 * x < (17:ℝ)
  · apply leaf left (14) (17) 64 left_ok22 <;> norm_num <;> linarith only [h21, h22]
  by_cases h23 : 512 * x < (139:ℝ)
  · apply leaf left (136) (139) 512 left_ok23 <;> norm_num <;> linarith only [h22, h23]
  by_cases h24 : 512 * x < (142:ℝ)
  · apply leaf left (139) (142) 512 left_ok24 <;> norm_num <;> linarith only [h23, h24]
  by_cases h25 : 256 * x < (74:ℝ)
  · apply leaf left (71) (74) 256 left_ok25 <;> norm_num <;> linarith only [h24, h25]
  by_cases h26 : 128 * x < (40:ℝ)
  · apply leaf left (37) (40) 128 left_ok26 <;> norm_num <;> linarith only [h25, h26]
  apply leaf left (5) (8) 16 left_ok27 <;> norm_num <;> linarith only [h26, h]

#print axioms left_sign

def right : List ℤ := [-1957465139763829481432981562564683905622371363541945383797020432739967713931364998471348896753388952308261900964546395402984472954, 3914563470836874842749907550631297613344005899108019754207125643459128511988164752809000699170894850218752941318728974336000000000, 12802945643378556742045692981852821044055073788359180973714742028324301521417505965371627674565850198511616000000000000000000000, 159660884928782229889940516019405451171063547644667159933215802434350916484535347570864834171931623424000000000000000000000000000, 205114260472703432379886694885975462319496864297888467357861579238616206533585434169356069732352000000000000000000000000000000000, -3420641292777466265112292016773444200138510676125124365166715159967030746481750796300124160000000000000000000000000000000000000000, -13471747250553665138288629669907291278748141007394577472368147166526373319483870806016000000000000000000000000000000000000000000000, 4786079912343771757778251044919739755231174066007344177821073485779309702676480000000000000000000000000000000000000000000000000000, 120246490664804610137078356259052955889837882131800217822075503863537860608000000000000000000000000000000000000000000000000000000000, 231346579544867779162983686165079120162516526857711421556426421043200000000000000000000000000000000000000000000000000000000000000000, -22878661055719392334838654928807574229868582453396436644003840000000000000000000000000000000000000000000000000000000000000000000000, -670138284372309173322343042834708856956894420503078371328000000000000000000000000000000000000000000000000000000000000000000000000000, -1016772020265169550197453114686943224813916765814784000000000000000000000000000000000000000000000000000000000000000000000000000000000, -635376098124760137836588045574407119536390144000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, -84157361168057868408225971555285336064000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 87096439075784587588795468087296000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 31268744056595174614106112000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

theorem right_ok0 :
    nonnegative (changeVar (250000) (257423) 500000 right) = true := by
  decide +kernel

theorem right_sign {x : ℝ} (lo : 1/2 ≤ x) (hi : x ≤ 257423/500000) :
    0 ≤ evalP right x := by
  rcases hi.eq_or_lt with h|h
  · rw [h]
    norm_num [right, evalP]
  clear hi
  apply leaf right (250000) (257423) 500000 right_ok0 <;> norm_num <;> linarith only [lo, h]

#print axioms right_sign

theorem identity (x : ℝ) : evalP left x = 1957467502495235211461053523909893045743994444091990073502434589799205984019073579402930129594180920908837365294372487168000000000 * (price x - toll x) := by
  simp only [left,evalP,price,toll,PriceII.V,Marked.M,η,ζ,L,unit,T_zero, T_one, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16]
  push_cast
  ring

theorem shift (x : ℝ) :
    evalP right x = 2*evalP left x + 3914935004990470422922107047819786091487988888183980147004869179598411968038147158805860259188361841817674730588744974336000000000*(x-1/2) := by
  simp only [left,right,evalP]
  push_cast
  ring

theorem low {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ 1/2) : toll x ≤ price x := by
  linarith only [left_sign lo hi,identity x]

theorem high {x : ℝ} (lo : 1/2 ≤ x) (hi : x ≤ 0.514846) :
    toll x ≤ price x + (x-1/2) := by
  have u := right_sign lo (show x ≤ 257423/500000 by linarith only [hi])
  linarith only [u,identity x,shift x]

#print axioms identity
#print axioms shift
#print axioms low
#print axioms high
end EdgeII
end D4
