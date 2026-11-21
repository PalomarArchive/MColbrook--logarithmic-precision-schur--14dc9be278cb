module
public import Schur.NativeScheduleCircuitValues00
public import Schur.NativeScheduleCircuitValues01
public import Schur.NativeScheduleCircuitValues02
public import Schur.NativeScheduleCircuitValues03
public import Schur.NativeScheduleCircuitValues04
public import Schur.NativeScheduleCircuitValues05
public import Schur.NativeScheduleCircuitValues06
public import Schur.NativeScheduleCircuitValues07
public import Schur.NativeScheduleCircuitValues08
public import Schur.NativeScheduleCircuitValues09
public import Schur.NativeScheduleCircuitValues10
public import Schur.NativeScheduleCircuitValues11
public import Schur.NativeScheduleCircuitValues12
public import Schur.NativeScheduleCircuitValues13
public import Schur.NativeScheduleCircuitValues14
public section
namespace SchurFormal.NativeSchedule.Circuit
open NativeControl
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem circuit_certificate : TableCertificates table 3 nodes := by
  exact
  ⟨(by intro i; fin_cases i <;> decide),rfl,node3_local,⟨(by intro i; fin_cases i <;> decide),rfl,node4_local,⟨(by intro i; fin_cases i <;> decide),rfl,node5_local,⟨(by intro i; fin_cases i <;> decide),rfl,node6_local,⟨(by intro i; fin_cases i <;> decide),rfl,node7_local,⟨(by intro i; fin_cases i <;> decide),rfl,node8_local,⟨(by intro i; fin_cases i <;> decide),rfl,node9_local,⟨(by intro i; fin_cases i <;> decide),rfl,node10_local,⟨(by intro i; fin_cases i <;> decide),rfl,node11_local,⟨(by intro i; fin_cases i <;> decide),rfl,node12_local,⟨(by intro i; fin_cases i <;> decide),rfl,node13_local,⟨(by intro i; fin_cases i <;> decide),rfl,node14_local,⟨(by intro i; fin_cases i <;> decide),rfl,node15_local,⟨(by intro i; fin_cases i <;> decide),rfl,node16_local,⟨(by intro i; fin_cases i <;> decide),rfl,node17_local,⟨(by intro i; fin_cases i <;> decide),rfl,node18_local,⟨(by intro i; fin_cases i <;> decide),rfl,node19_local,⟨(by intro i; fin_cases i <;> decide),rfl,node20_local,⟨(by intro i; fin_cases i <;> decide),rfl,node21_local,⟨(by intro i; fin_cases i <;> decide),rfl,node22_local,⟨(by intro i; fin_cases i <;> decide),rfl,node23_local,⟨(by intro i; fin_cases i <;> decide),rfl,node24_local,⟨(by intro i; fin_cases i <;> decide),rfl,node25_local,⟨(by intro i; fin_cases i <;> decide),rfl,node26_local,⟨(by intro i; fin_cases i <;> decide),rfl,node27_local,⟨(by intro i; fin_cases i <;> decide),rfl,node28_local,⟨(by intro i; fin_cases i <;> decide),rfl,node29_local,⟨(by intro i; fin_cases i <;> decide),rfl,node30_local,⟨(by intro i; fin_cases i <;> decide),rfl,node31_local,⟨(by intro i; fin_cases i <;> decide),rfl,node32_local,⟨(by intro i; fin_cases i <;> decide),rfl,node33_local,⟨(by intro i; fin_cases i <;> decide),rfl,node34_local,⟨(by intro i; fin_cases i <;> decide),rfl,node35_local,⟨(by intro i; fin_cases i <;> decide),rfl,node36_local,⟨(by intro i; fin_cases i <;> decide),rfl,node37_local,⟨(by intro i; fin_cases i <;> decide),rfl,node38_local,⟨(by intro i; fin_cases i <;> decide),rfl,node39_local,⟨(by intro i; fin_cases i <;> decide),rfl,node40_local,⟨(by intro i; fin_cases i <;> decide),rfl,node41_local,⟨(by intro i; fin_cases i <;> decide),rfl,node42_local,⟨(by intro i; fin_cases i <;> decide),rfl,node43_local,⟨(by intro i; fin_cases i <;> decide),rfl,node44_local,⟨(by intro i; fin_cases i <;> decide),rfl,node45_local,⟨(by intro i; fin_cases i <;> decide),rfl,node46_local,⟨(by intro i; fin_cases i <;> decide),rfl,node47_local,⟨(by intro i; fin_cases i <;> decide),rfl,node48_local,⟨(by intro i; fin_cases i <;> decide),rfl,node49_local,⟨(by intro i; fin_cases i <;> decide),rfl,node50_local,⟨(by intro i; fin_cases i <;> decide),rfl,node51_local,⟨(by intro i; fin_cases i <;> decide),rfl,node52_local,⟨(by intro i; fin_cases i <;> decide),rfl,node53_local,⟨(by intro i; fin_cases i <;> decide),rfl,node54_local,⟨(by intro i; fin_cases i <;> decide),rfl,node55_local,⟨(by intro i; fin_cases i <;> decide),rfl,node56_local,⟨(by intro i; fin_cases i <;> decide),rfl,node57_local,⟨(by intro i; fin_cases i <;> decide),rfl,node58_local,⟨(by intro i; fin_cases i <;> decide),rfl,node59_local,⟨(by intro i; fin_cases i <;> decide),rfl,node60_local,⟨(by intro i; fin_cases i <;> decide),rfl,node61_local,⟨(by intro i; fin_cases i <;> decide),rfl,node62_local,⟨(by intro i; fin_cases i <;> decide),rfl,node63_local,⟨(by intro i; fin_cases i <;> decide),rfl,node64_local,⟨(by intro i; fin_cases i <;> decide),rfl,node65_local,⟨(by intro i; fin_cases i <;> decide),rfl,node66_local,⟨(by intro i; fin_cases i <;> decide),rfl,node67_local,⟨(by intro i; fin_cases i <;> decide),rfl,node68_local,⟨(by intro i; fin_cases i <;> decide),rfl,node69_local,⟨(by intro i; fin_cases i <;> decide),rfl,node70_local,⟨(by intro i; fin_cases i <;> decide),rfl,node71_local,⟨(by intro i; fin_cases i <;> decide),rfl,node72_local,⟨(by intro i; fin_cases i <;> decide),rfl,node73_local,⟨(by intro i; fin_cases i <;> decide),rfl,node74_local,⟨(by intro i; fin_cases i <;> decide),rfl,node75_local,⟨(by intro i; fin_cases i <;> decide),rfl,node76_local,⟨(by intro i; fin_cases i <;> decide),rfl,node77_local,⟨(by intro i; fin_cases i <;> decide),rfl,node78_local,⟨(by intro i; fin_cases i <;> decide),rfl,node79_local,⟨(by intro i; fin_cases i <;> decide),rfl,node80_local,⟨(by intro i; fin_cases i <;> decide),rfl,node81_local,⟨(by intro i; fin_cases i <;> decide),rfl,node82_local,⟨(by intro i; fin_cases i <;> decide),rfl,node83_local,⟨(by intro i; fin_cases i <;> decide),rfl,node84_local,⟨(by intro i; fin_cases i <;> decide),rfl,node85_local,⟨(by intro i; fin_cases i <;> decide),rfl,node86_local,⟨(by intro i; fin_cases i <;> decide),rfl,node87_local,⟨(by intro i; fin_cases i <;> decide),rfl,node88_local,⟨(by intro i; fin_cases i <;> decide),rfl,node89_local,⟨(by intro i; fin_cases i <;> decide),rfl,node90_local,⟨(by intro i; fin_cases i <;> decide),rfl,node91_local,⟨(by intro i; fin_cases i <;> decide),rfl,node92_local,⟨(by intro i; fin_cases i <;> decide),rfl,node93_local,⟨(by intro i; fin_cases i <;> decide),rfl,node94_local,⟨(by intro i; fin_cases i <;> decide),rfl,node95_local,⟨(by intro i; fin_cases i <;> decide),rfl,node96_local,⟨(by intro i; fin_cases i <;> decide),rfl,node97_local,⟨(by intro i; fin_cases i <;> decide),rfl,node98_local,⟨(by intro i; fin_cases i <;> decide),rfl,node99_local,⟨(by intro i; fin_cases i <;> decide),rfl,node100_local,⟨(by intro i; fin_cases i <;> decide),rfl,node101_local,⟨(by intro i; fin_cases i <;> decide),rfl,node102_local,⟨(by intro i; fin_cases i <;> decide),rfl,node103_local,⟨(by intro i; fin_cases i <;> decide),rfl,node104_local,⟨(by intro i; fin_cases i <;> decide),rfl,node105_local,⟨(by intro i; fin_cases i <;> decide),rfl,node106_local,⟨(by intro i; fin_cases i <;> decide),rfl,node107_local,⟨(by intro i; fin_cases i <;> decide),rfl,node108_local,⟨(by intro i; fin_cases i <;> decide),rfl,node109_local,⟨(by intro i; fin_cases i <;> decide),rfl,node110_local,⟨(by intro i; fin_cases i <;> decide),rfl,node111_local,⟨(by intro i; fin_cases i <;> decide),rfl,node112_local,⟨(by intro i; fin_cases i <;> decide),rfl,node113_local,⟨(by intro i; fin_cases i <;> decide),rfl,node114_local,⟨(by intro i; fin_cases i <;> decide),rfl,node115_local,⟨(by intro i; fin_cases i <;> decide),rfl,node116_local,⟨(by intro i; fin_cases i <;> decide),rfl,node117_local,⟨(by intro i; fin_cases i <;> decide),rfl,node118_local,⟨(by intro i; fin_cases i <;> decide),rfl,node119_local,⟨(by intro i; fin_cases i <;> decide),rfl,node120_local,⟨(by intro i; fin_cases i <;> decide),rfl,node121_local,⟨(by intro i; fin_cases i <;> decide),rfl,node122_local,⟨(by intro i; fin_cases i <;> decide),rfl,node123_local,⟨(by intro i; fin_cases i <;> decide),rfl,node124_local,⟨(by intro i; fin_cases i <;> decide),rfl,node125_local,⟨(by intro i; fin_cases i <;> decide),rfl,node126_local,⟨(by intro i; fin_cases i <;> decide),rfl,node127_local,⟨(by intro i; fin_cases i <;> decide),rfl,node128_local,⟨(by intro i; fin_cases i <;> decide),rfl,node129_local,⟨(by intro i; fin_cases i <;> decide),rfl,node130_local,⟨(by intro i; fin_cases i <;> decide),rfl,node131_local,⟨(by intro i; fin_cases i <;> decide),rfl,node132_local,⟨(by intro i; fin_cases i <;> decide),rfl,node133_local,⟨(by intro i; fin_cases i <;> decide),rfl,node134_local,⟨(by intro i; fin_cases i <;> decide),rfl,node135_local,⟨(by intro i; fin_cases i <;> decide),rfl,node136_local,⟨(by intro i; fin_cases i <;> decide),rfl,node137_local,⟨(by intro i; fin_cases i <;> decide),rfl,node138_local,⟨(by intro i; fin_cases i <;> decide),rfl,node139_local,⟨(by intro i; fin_cases i <;> decide),rfl,node140_local,⟨(by intro i; fin_cases i <;> decide),rfl,node141_local,⟨(by intro i; fin_cases i <;> decide),rfl,node142_local,⟨(by intro i; fin_cases i <;> decide),rfl,node143_local,⟨(by intro i; fin_cases i <;> decide),rfl,node144_local,⟨(by intro i; fin_cases i <;> decide),rfl,node145_local,⟨(by intro i; fin_cases i <;> decide),rfl,node146_local,⟨(by intro i; fin_cases i <;> decide),rfl,node147_local,⟨(by intro i; fin_cases i <;> decide),rfl,node148_local,⟨(by intro i; fin_cases i <;> decide),rfl,node149_local,⟨(by intro i; fin_cases i <;> decide),rfl,node150_local,⟨(by intro i; fin_cases i <;> decide),rfl,node151_local,⟨(by intro i; fin_cases i <;> decide),rfl,node152_local,⟨(by intro i; fin_cases i <;> decide),rfl,node153_local,⟨(by intro i; fin_cases i <;> decide),rfl,node154_local,⟨(by intro i; fin_cases i <;> decide),rfl,node155_local,⟨(by intro i; fin_cases i <;> decide),rfl,node156_local,⟨(by intro i; fin_cases i <;> decide),rfl,node157_local,⟨(by intro i; fin_cases i <;> decide),rfl,node158_local,⟨(by intro i; fin_cases i <;> decide),rfl,node159_local,⟨(by intro i; fin_cases i <;> decide),rfl,node160_local,⟨(by intro i; fin_cases i <;> decide),rfl,node161_local,⟨(by intro i; fin_cases i <;> decide),rfl,node162_local,⟨(by intro i; fin_cases i <;> decide),rfl,node163_local,⟨(by intro i; fin_cases i <;> decide),rfl,node164_local,⟨(by intro i; fin_cases i <;> decide),rfl,node165_local,⟨(by intro i; fin_cases i <;> decide),rfl,node166_local,⟨(by intro i; fin_cases i <;> decide),rfl,node167_local,⟨(by intro i; fin_cases i <;> decide),rfl,node168_local,⟨(by intro i; fin_cases i <;> decide),rfl,node169_local,⟨(by intro i; fin_cases i <;> decide),rfl,node170_local,⟨(by intro i; fin_cases i <;> decide),rfl,node171_local,⟨(by intro i; fin_cases i <;> decide),rfl,node172_local,⟨(by intro i; fin_cases i <;> decide),rfl,node173_local,⟨(by intro i; fin_cases i <;> decide),rfl,node174_local,⟨(by intro i; fin_cases i <;> decide),rfl,node175_local,⟨(by intro i; fin_cases i <;> decide),rfl,node176_local,⟨(by intro i; fin_cases i <;> decide),rfl,node177_local,⟨(by intro i; fin_cases i <;> decide),rfl,node178_local,⟨(by intro i; fin_cases i <;> decide),rfl,node179_local,⟨(by intro i; fin_cases i <;> decide),rfl,node180_local,⟨(by intro i; fin_cases i <;> decide),rfl,node181_local,⟨(by intro i; fin_cases i <;> decide),rfl,node182_local,⟨(by intro i; fin_cases i <;> decide),rfl,node183_local,⟨(by intro i; fin_cases i <;> decide),rfl,node184_local,⟨(by intro i; fin_cases i <;> decide),rfl,node185_local,⟨(by intro i; fin_cases i <;> decide),rfl,node186_local,⟨(by intro i; fin_cases i <;> decide),rfl,node187_local,⟨(by intro i; fin_cases i <;> decide),rfl,node188_local,⟨(by intro i; fin_cases i <;> decide),rfl,node189_local,⟨(by intro i; fin_cases i <;> decide),rfl,node190_local,⟨(by intro i; fin_cases i <;> decide),rfl,node191_local,⟨(by intro i; fin_cases i <;> decide),rfl,node192_local,⟨(by intro i; fin_cases i <;> decide),rfl,node193_local,⟨(by intro i; fin_cases i <;> decide),rfl,node194_local,⟨(by intro i; fin_cases i <;> decide),rfl,node195_local,⟨(by intro i; fin_cases i <;> decide),rfl,node196_local,⟨(by intro i; fin_cases i <;> decide),rfl,node197_local,⟨(by intro i; fin_cases i <;> decide),rfl,node198_local,⟨(by intro i; fin_cases i <;> decide),rfl,node199_local,⟨(by intro i; fin_cases i <;> decide),rfl,node200_local,⟨(by intro i; fin_cases i <;> decide),rfl,node201_local,⟨(by intro i; fin_cases i <;> decide),rfl,node202_local,⟨(by intro i; fin_cases i <;> decide),rfl,node203_local,⟨(by intro i; fin_cases i <;> decide),rfl,node204_local,⟨(by intro i; fin_cases i <;> decide),rfl,node205_local,⟨(by intro i; fin_cases i <;> decide),rfl,node206_local,⟨(by intro i; fin_cases i <;> decide),rfl,node207_local,⟨(by intro i; fin_cases i <;> decide),rfl,node208_local,⟨(by intro i; fin_cases i <;> decide),rfl,node209_local,⟨(by intro i; fin_cases i <;> decide),rfl,node210_local,⟨(by intro i; fin_cases i <;> decide),rfl,node211_local,⟨(by intro i; fin_cases i <;> decide),rfl,node212_local,⟨(by intro i; fin_cases i <;> decide),rfl,node213_local,⟨(by intro i; fin_cases i <;> decide),rfl,node214_local,⟨(by intro i; fin_cases i <;> decide),rfl,node215_local,⟨(by intro i; fin_cases i <;> decide),rfl,node216_local,⟨(by intro i; fin_cases i <;> decide),rfl,node217_local,⟨(by intro i; fin_cases i <;> decide),rfl,node218_local,⟨(by intro i; fin_cases i <;> decide),rfl,node219_local,⟨(by intro i; fin_cases i <;> decide),rfl,node220_local,⟨(by intro i; fin_cases i <;> decide),rfl,node221_local,⟨(by intro i; fin_cases i <;> decide),rfl,node222_local,⟨(by intro i; fin_cases i <;> decide),rfl,node223_local,⟨(by intro i; fin_cases i <;> decide),rfl,node224_local,⟨(by intro i; fin_cases i <;> decide),rfl,node225_local,⟨(by intro i; fin_cases i <;> decide),rfl,node226_local,⟨(by intro i; fin_cases i <;> decide),rfl,node227_local,⟨(by intro i; fin_cases i <;> decide),rfl,node228_local,⟨(by intro i; fin_cases i <;> decide),rfl,node229_local,⟨(by intro i; fin_cases i <;> decide),rfl,node230_local,⟨(by intro i; fin_cases i <;> decide),rfl,node231_local,⟨(by intro i; fin_cases i <;> decide),rfl,node232_local,⟨(by intro i; fin_cases i <;> decide),rfl,node233_local,⟨(by intro i; fin_cases i <;> decide),rfl,node234_local,⟨(by intro i; fin_cases i <;> decide),rfl,node235_local,⟨(by intro i; fin_cases i <;> decide),rfl,node236_local,⟨(by intro i; fin_cases i <;> decide),rfl,node237_local,⟨(by intro i; fin_cases i <;> decide),rfl,node238_local,⟨(by intro i; fin_cases i <;> decide),rfl,node239_local,⟨(by intro i; fin_cases i <;> decide),rfl,node240_local,⟨(by intro i; fin_cases i <;> decide),rfl,node241_local,⟨(by intro i; fin_cases i <;> decide),rfl,node242_local,⟨(by intro i; fin_cases i <;> decide),rfl,node243_local,⟨(by intro i; fin_cases i <;> decide),rfl,node244_local,⟨(by intro i; fin_cases i <;> decide),rfl,node245_local,⟨(by intro i; fin_cases i <;> decide),rfl,node246_local,⟨(by intro i; fin_cases i <;> decide),rfl,node247_local,⟨(by intro i; fin_cases i <;> decide),rfl,node248_local,⟨(by intro i; fin_cases i <;> decide),rfl,node249_local,⟨(by intro i; fin_cases i <;> decide),rfl,node250_local,⟨(by intro i; fin_cases i <;> decide),rfl,node251_local,⟨(by intro i; fin_cases i <;> decide),rfl,node252_local,⟨(by intro i; fin_cases i <;> decide),rfl,node253_local,⟨(by intro i; fin_cases i <;> decide),rfl,node254_local,⟨(by intro i; fin_cases i <;> decide),rfl,node255_local,⟨(by intro i; fin_cases i <;> decide),rfl,node256_local,⟨(by intro i; fin_cases i <;> decide),rfl,node257_local,⟨(by intro i; fin_cases i <;> decide),rfl,node258_local,⟨(by intro i; fin_cases i <;> decide),rfl,node259_local,⟨(by intro i; fin_cases i <;> decide),rfl,node260_local,⟨(by intro i; fin_cases i <;> decide),rfl,node261_local,⟨(by intro i; fin_cases i <;> decide),rfl,node262_local,⟨(by intro i; fin_cases i <;> decide),rfl,node263_local,⟨(by intro i; fin_cases i <;> decide),rfl,node264_local,⟨(by intro i; fin_cases i <;> decide),rfl,node265_local,⟨(by intro i; fin_cases i <;> decide),rfl,node266_local,⟨(by intro i; fin_cases i <;> decide),rfl,node267_local,⟨(by intro i; fin_cases i <;> decide),rfl,node268_local,⟨(by intro i; fin_cases i <;> decide),rfl,node269_local,⟨(by intro i; fin_cases i <;> decide),rfl,node270_local,⟨(by intro i; fin_cases i <;> decide),rfl,node271_local,⟨(by intro i; fin_cases i <;> decide),rfl,node272_local,⟨(by intro i; fin_cases i <;> decide),rfl,node273_local,⟨(by intro i; fin_cases i <;> decide),rfl,node274_local,⟨(by intro i; fin_cases i <;> decide),rfl,node275_local,⟨(by intro i; fin_cases i <;> decide),rfl,node276_local,⟨(by intro i; fin_cases i <;> decide),rfl,node277_local,⟨(by intro i; fin_cases i <;> decide),rfl,node278_local,⟨(by intro i; fin_cases i <;> decide),rfl,node279_local,⟨(by intro i; fin_cases i <;> decide),rfl,node280_local,⟨(by intro i; fin_cases i <;> decide),rfl,node281_local,⟨(by intro i; fin_cases i <;> decide),rfl,node282_local,⟨(by intro i; fin_cases i <;> decide),rfl,node283_local,⟨(by intro i; fin_cases i <;> decide),rfl,node284_local,⟨(by intro i; fin_cases i <;> decide),rfl,node285_local,⟨(by intro i; fin_cases i <;> decide),rfl,node286_local,⟨(by intro i; fin_cases i <;> decide),rfl,node287_local,⟨(by intro i; fin_cases i <;> decide),rfl,node288_local,⟨(by intro i; fin_cases i <;> decide),rfl,node289_local,⟨(by intro i; fin_cases i <;> decide),rfl,node290_local,⟨(by intro i; fin_cases i <;> decide),rfl,node291_local,⟨(by intro i; fin_cases i <;> decide),rfl,node292_local,⟨(by intro i; fin_cases i <;> decide),rfl,node293_local,⟨(by intro i; fin_cases i <;> decide),rfl,node294_local,⟨(by intro i; fin_cases i <;> decide),rfl,node295_local,⟨(by intro i; fin_cases i <;> decide),rfl,node296_local,⟨(by intro i; fin_cases i <;> decide),rfl,node297_local,⟨(by intro i; fin_cases i <;> decide),rfl,node298_local,⟨(by intro i; fin_cases i <;> decide),rfl,node299_local,⟨(by intro i; fin_cases i <;> decide),rfl,node300_local,⟨(by intro i; fin_cases i <;> decide),rfl,node301_local,⟨(by intro i; fin_cases i <;> decide),rfl,node302_local,⟨(by intro i; fin_cases i <;> decide),rfl,node303_local,⟨(by intro i; fin_cases i <;> decide),rfl,node304_local,⟨(by intro i; fin_cases i <;> decide),rfl,node305_local,⟨(by intro i; fin_cases i <;> decide),rfl,node306_local,⟨(by intro i; fin_cases i <;> decide),rfl,node307_local,⟨(by intro i; fin_cases i <;> decide),rfl,node308_local,⟨(by intro i; fin_cases i <;> decide),rfl,node309_local,⟨(by intro i; fin_cases i <;> decide),rfl,node310_local,⟨(by intro i; fin_cases i <;> decide),rfl,node311_local,⟨(by intro i; fin_cases i <;> decide),rfl,node312_local,⟨(by intro i; fin_cases i <;> decide),rfl,node313_local,⟨(by intro i; fin_cases i <;> decide),rfl,node314_local,⟨(by intro i; fin_cases i <;> decide),rfl,node315_local,⟨(by intro i; fin_cases i <;> decide),rfl,node316_local,⟨(by intro i; fin_cases i <;> decide),rfl,node317_local,⟨(by intro i; fin_cases i <;> decide),rfl,node318_local,⟨(by intro i; fin_cases i <;> decide),rfl,node319_local,⟨(by intro i; fin_cases i <;> decide),rfl,node320_local,⟨(by intro i; fin_cases i <;> decide),rfl,node321_local,⟨(by intro i; fin_cases i <;> decide),rfl,node322_local,⟨(by intro i; fin_cases i <;> decide),rfl,node323_local,⟨(by intro i; fin_cases i <;> decide),rfl,node324_local,⟨(by intro i; fin_cases i <;> decide),rfl,node325_local,⟨(by intro i; fin_cases i <;> decide),rfl,node326_local,⟨(by intro i; fin_cases i <;> decide),rfl,node327_local,⟨(by intro i; fin_cases i <;> decide),rfl,node328_local,⟨(by intro i; fin_cases i <;> decide),rfl,node329_local,⟨(by intro i; fin_cases i <;> decide),rfl,node330_local,⟨(by intro i; fin_cases i <;> decide),rfl,node331_local,⟨(by intro i; fin_cases i <;> decide),rfl,node332_local,⟨(by intro i; fin_cases i <;> decide),rfl,node333_local,⟨(by intro i; fin_cases i <;> decide),rfl,node334_local,⟨(by intro i; fin_cases i <;> decide),rfl,node335_local,⟨(by intro i; fin_cases i <;> decide),rfl,node336_local,⟨(by intro i; fin_cases i <;> decide),rfl,node337_local,⟨(by intro i; fin_cases i <;> decide),rfl,node338_local,⟨(by intro i; fin_cases i <;> decide),rfl,node339_local,⟨(by intro i; fin_cases i <;> decide),rfl,node340_local,⟨(by intro i; fin_cases i <;> decide),rfl,node341_local,⟨(by intro i; fin_cases i <;> decide),rfl,node342_local,⟨(by intro i; fin_cases i <;> decide),rfl,node343_local,⟨(by intro i; fin_cases i <;> decide),rfl,node344_local,⟨(by intro i; fin_cases i <;> decide),rfl,node345_local,⟨(by intro i; fin_cases i <;> decide),rfl,node346_local,⟨(by intro i; fin_cases i <;> decide),rfl,node347_local,⟨(by intro i; fin_cases i <;> decide),rfl,node348_local,⟨(by intro i; fin_cases i <;> decide),rfl,node349_local,⟨(by intro i; fin_cases i <;> decide),rfl,node350_local,⟨(by intro i; fin_cases i <;> decide),rfl,node351_local,⟨(by intro i; fin_cases i <;> decide),rfl,node352_local,⟨(by intro i; fin_cases i <;> decide),rfl,node353_local,⟨(by intro i; fin_cases i <;> decide),rfl,node354_local,⟨(by intro i; fin_cases i <;> decide),rfl,node355_local,⟨(by intro i; fin_cases i <;> decide),rfl,node356_local,⟨(by intro i; fin_cases i <;> decide),rfl,node357_local,⟨(by intro i; fin_cases i <;> decide),rfl,node358_local,⟨(by intro i; fin_cases i <;> decide),rfl,node359_local,⟨(by intro i; fin_cases i <;> decide),rfl,node360_local,⟨(by intro i; fin_cases i <;> decide),rfl,node361_local,⟨(by intro i; fin_cases i <;> decide),rfl,node362_local,⟨(by intro i; fin_cases i <;> decide),rfl,node363_local,⟨(by intro i; fin_cases i <;> decide),rfl,node364_local,⟨(by intro i; fin_cases i <;> decide),rfl,node365_local,⟨(by intro i; fin_cases i <;> decide),rfl,node366_local,⟨(by intro i; fin_cases i <;> decide),rfl,node367_local,⟨(by intro i; fin_cases i <;> decide),rfl,node368_local,⟨(by intro i; fin_cases i <;> decide),rfl,node369_local,⟨(by intro i; fin_cases i <;> decide),rfl,node370_local,⟨(by intro i; fin_cases i <;> decide),rfl,node371_local,⟨(by intro i; fin_cases i <;> decide),rfl,node372_local,⟨(by intro i; fin_cases i <;> decide),rfl,node373_local,⟨(by intro i; fin_cases i <;> decide),rfl,node374_local,⟨(by intro i; fin_cases i <;> decide),rfl,node375_local,⟨(by intro i; fin_cases i <;> decide),rfl,node376_local,⟨(by intro i; fin_cases i <;> decide),rfl,node377_local,⟨(by intro i; fin_cases i <;> decide),rfl,node378_local,⟨(by intro i; fin_cases i <;> decide),rfl,node379_local,⟨(by intro i; fin_cases i <;> decide),rfl,node380_local,⟨(by intro i; fin_cases i <;> decide),rfl,node381_local,⟨(by intro i; fin_cases i <;> decide),rfl,node382_local,⟨(by intro i; fin_cases i <;> decide),rfl,node383_local,⟨(by intro i; fin_cases i <;> decide),rfl,node384_local,⟨(by intro i; fin_cases i <;> decide),rfl,node385_local,⟨(by intro i; fin_cases i <;> decide),rfl,node386_local,⟨(by intro i; fin_cases i <;> decide),rfl,node387_local,⟨(by intro i; fin_cases i <;> decide),rfl,node388_local,⟨(by intro i; fin_cases i <;> decide),rfl,node389_local,⟨(by intro i; fin_cases i <;> decide),rfl,node390_local,⟨(by intro i; fin_cases i <;> decide),rfl,node391_local,⟨(by intro i; fin_cases i <;> decide),rfl,node392_local,⟨(by intro i; fin_cases i <;> decide),rfl,node393_local,⟨(by intro i; fin_cases i <;> decide),rfl,node394_local,⟨(by intro i; fin_cases i <;> decide),rfl,node395_local,⟨(by intro i; fin_cases i <;> decide),rfl,node396_local,⟨(by intro i; fin_cases i <;> decide),rfl,node397_local,⟨(by intro i; fin_cases i <;> decide),rfl,node398_local,⟨(by intro i; fin_cases i <;> decide),rfl,node399_local,⟨(by intro i; fin_cases i <;> decide),rfl,node400_local,⟨(by intro i; fin_cases i <;> decide),rfl,node401_local,⟨(by intro i; fin_cases i <;> decide),rfl,node402_local,⟨(by intro i; fin_cases i <;> decide),rfl,node403_local,⟨(by intro i; fin_cases i <;> decide),rfl,node404_local,⟨(by intro i; fin_cases i <;> decide),rfl,node405_local,⟨(by intro i; fin_cases i <;> decide),rfl,node406_local,⟨(by intro i; fin_cases i <;> decide),rfl,node407_local,⟨(by intro i; fin_cases i <;> decide),rfl,node408_local,⟨(by intro i; fin_cases i <;> decide),rfl,node409_local,⟨(by intro i; fin_cases i <;> decide),rfl,node410_local,⟨(by intro i; fin_cases i <;> decide),rfl,node411_local,⟨(by intro i; fin_cases i <;> decide),rfl,node412_local,⟨(by intro i; fin_cases i <;> decide),rfl,node413_local,⟨(by intro i; fin_cases i <;> decide),rfl,node414_local,⟨(by intro i; fin_cases i <;> decide),rfl,node415_local,⟨(by intro i; fin_cases i <;> decide),rfl,node416_local,⟨(by intro i; fin_cases i <;> decide),rfl,node417_local,⟨(by intro i; fin_cases i <;> decide),rfl,node418_local,⟨(by intro i; fin_cases i <;> decide),rfl,node419_local,⟨(by intro i; fin_cases i <;> decide),rfl,node420_local,⟨(by intro i; fin_cases i <;> decide),rfl,node421_local,⟨(by intro i; fin_cases i <;> decide),rfl,node422_local,⟨(by intro i; fin_cases i <;> decide),rfl,node423_local,⟨(by intro i; fin_cases i <;> decide),rfl,node424_local,⟨(by intro i; fin_cases i <;> decide),rfl,node425_local,⟨(by intro i; fin_cases i <;> decide),rfl,node426_local,⟨(by intro i; fin_cases i <;> decide),rfl,node427_local,⟨(by intro i; fin_cases i <;> decide),rfl,node428_local,⟨(by intro i; fin_cases i <;> decide),rfl,node429_local,⟨(by intro i; fin_cases i <;> decide),rfl,node430_local,⟨(by intro i; fin_cases i <;> decide),rfl,node431_local,⟨(by intro i; fin_cases i <;> decide),rfl,node432_local,⟨(by intro i; fin_cases i <;> decide),rfl,node433_local,⟨(by intro i; fin_cases i <;> decide),rfl,node434_local,⟨(by intro i; fin_cases i <;> decide),rfl,node435_local,⟨(by intro i; fin_cases i <;> decide),rfl,node436_local,⟨(by intro i; fin_cases i <;> decide),rfl,node437_local,⟨(by intro i; fin_cases i <;> decide),rfl,node438_local,⟨(by intro i; fin_cases i <;> decide),rfl,node439_local,⟨(by intro i; fin_cases i <;> decide),rfl,node440_local,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem table_inputs (r : ℕ) (hr : r < 3) :
    inputSyntax r = table r := by
  interval_cases r <;> rfl

theorem circuit_values (args : Fin 3 → ℕ) (r : ℕ) (hr : r < 441) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) r =
      eval args (table r) := by
  apply tableCertificates_values table nodes circuit_certificate table_inputs args r
  simpa only [nodes,List.length_cons,List.length_nil] using hr

theorem table_orderExpr : table 0 = orderExpr := by rfl
theorem value_orderExpr (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 0 =
      eval args (orderExpr) := by
  rw [circuit_values args 0 (by decide),table_orderExpr]

theorem table_deltaExponentExpr : table 1 = deltaExponentExpr := by rfl
theorem value_deltaExponentExpr (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 1 =
      eval args (deltaExponentExpr) := by
  rw [circuit_values args 1 (by decide),table_deltaExponentExpr]

theorem table_failureExponentExpr : table 2 = failureExponentExpr := by rfl
theorem value_failureExponentExpr (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 2 =
      eval args (failureExponentExpr) := by
  rw [circuit_values args 2 (by decide),table_failureExponentExpr]

theorem table_orderFraction_num : table 0 = orderFraction.num := by rfl
theorem value_orderFraction_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 0 =
      eval args (orderFraction.num) := by
  rw [circuit_values args 0 (by decide),table_orderFraction_num]

theorem table_orderFraction_den : table 3 = orderFraction.den := by rfl
theorem value_orderFraction_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 3 =
      eval args (orderFraction.den) := by
  rw [circuit_values args 3 (by decide),table_orderFraction_den]

theorem table_deltaExpr_num : table 3 = deltaExpr.num := by rfl
theorem value_deltaExpr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 3 =
      eval args (deltaExpr.num) := by
  rw [circuit_values args 3 (by decide),table_deltaExpr_num]

theorem table_deltaExpr_den : table 4 = deltaExpr.den := by rfl
theorem value_deltaExpr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 4 =
      eval args (deltaExpr.den) := by
  rw [circuit_values args 4 (by decide),table_deltaExpr_den]

theorem table_failureExpr_num : table 3 = failureExpr.num := by rfl
theorem value_failureExpr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 3 =
      eval args (failureExpr.num) := by
  rw [circuit_values args 3 (by decide),table_failureExpr_num]

theorem table_failureExpr_den : table 5 = failureExpr.den := by rfl
theorem value_failureExpr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 5 =
      eval args (failureExpr.den) := by
  rw [circuit_values args 5 (by decide),table_failureExpr_den]

theorem table_betaExpr_num : table 7 = betaExpr.num := by rfl
theorem value_betaExpr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 7 =
      eval args (betaExpr.num) := by
  rw [circuit_values args 7 (by decide),table_betaExpr_num]

theorem table_betaExpr_den : table 8 = betaExpr.den := by rfl
theorem value_betaExpr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 8 =
      eval args (betaExpr.den) := by
  rw [circuit_values args 8 (by decide),table_betaExpr_den]

theorem table_ellArgument_num : table 13 = ellArgument.num := by rfl
theorem value_ellArgument_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 13 =
      eval args (ellArgument.num) := by
  rw [circuit_values args 13 (by decide),table_ellArgument_num]

theorem table_ellArgument_den : table 14 = ellArgument.den := by rfl
theorem value_ellArgument_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 14 =
      eval args (ellArgument.den) := by
  rw [circuit_values args 14 (by decide),table_ellArgument_den]

theorem table_ellExpr : table 18 = ellExpr := by rfl
theorem value_ellExpr (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 18 =
      eval args (ellExpr) := by
  rw [circuit_values args 18 (by decide),table_ellExpr]

theorem table_widthExpr : table 19 = widthExpr := by rfl
theorem value_widthExpr (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 19 =
      eval args (widthExpr) := by
  rw [circuit_values args 19 (by decide),table_widthExpr]

theorem table_widthFraction_num : table 19 = widthFraction.num := by rfl
theorem value_widthFraction_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 19 =
      eval args (widthFraction.num) := by
  rw [circuit_values args 19 (by decide),table_widthFraction_num]

theorem table_widthFraction_den : table 3 = widthFraction.den := by rfl
theorem value_widthFraction_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 3 =
      eval args (widthFraction.den) := by
  rw [circuit_values args 3 (by decide),table_widthFraction_den]

theorem table_gaussianExpr_num : table 20 = gaussianExpr.num := by rfl
theorem value_gaussianExpr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 20 =
      eval args (gaussianExpr.num) := by
  rw [circuit_values args 20 (by decide),table_gaussianExpr_num]

theorem table_gaussianExpr_den : table 7 = gaussianExpr.den := by rfl
theorem value_gaussianExpr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 7 =
      eval args (gaussianExpr.den) := by
  rw [circuit_values args 7 (by decide),table_gaussianExpr_den]

theorem table_sigmaArgument : table 22 = sigmaArgument := by rfl
theorem value_sigmaArgument (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 22 =
      eval args (sigmaArgument) := by
  rw [circuit_values args 22 (by decide),table_sigmaArgument]

theorem table_sigmaExpr_num : table 25 = sigmaExpr.num := by rfl
theorem value_sigmaExpr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 25 =
      eval args (sigmaExpr.num) := by
  rw [circuit_values args 25 (by decide),table_sigmaExpr_num]

theorem table_sigmaExpr_den : table 26 = sigmaExpr.den := by rfl
theorem value_sigmaExpr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 26 =
      eval args (sigmaExpr.den) := by
  rw [circuit_values args 26 (by decide),table_sigmaExpr_den]

theorem table_amplitudeExponentExpr : table 30 = amplitudeExponentExpr := by rfl
theorem value_amplitudeExponentExpr (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 30 =
      eval args (amplitudeExponentExpr) := by
  rw [circuit_values args 30 (by decide),table_amplitudeExponentExpr]

theorem table_gammaExpr_num : table 7 = gammaExpr.num := by rfl
theorem value_gammaExpr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 7 =
      eval args (gammaExpr.num) := by
  rw [circuit_values args 7 (by decide),table_gammaExpr_num]

theorem table_gammaExpr_den : table 32 = gammaExpr.den := by rfl
theorem value_gammaExpr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 32 =
      eval args (gammaExpr.den) := by
  rw [circuit_values args 32 (by decide),table_gammaExpr_den]

theorem table_conditionArgument_num : table 39 = conditionArgument.num := by rfl
theorem value_conditionArgument_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 39 =
      eval args (conditionArgument.num) := by
  rw [circuit_values args 39 (by decide),table_conditionArgument_num]

theorem table_conditionArgument_den : table 40 = conditionArgument.den := by rfl
theorem value_conditionArgument_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 40 =
      eval args (conditionArgument.den) := by
  rw [circuit_values args 40 (by decide),table_conditionArgument_den]

theorem table_conditionExpr_num : table 42 = conditionExpr.num := by rfl
theorem value_conditionExpr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 42 =
      eval args (conditionExpr.num) := by
  rw [circuit_values args 42 (by decide),table_conditionExpr_num]

theorem table_conditionExpr_den : table 3 = conditionExpr.den := by rfl
theorem value_conditionExpr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 3 =
      eval args (conditionExpr.den) := by
  rw [circuit_values args 3 (by decide),table_conditionExpr_den]

theorem table_gapArgument_num : table 55 = gapArgument.num := by rfl
theorem value_gapArgument_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 55 =
      eval args (gapArgument.num) := by
  rw [circuit_values args 55 (by decide),table_gapArgument_num]

theorem table_gapArgument_den : table 56 = gapArgument.den := by rfl
theorem value_gapArgument_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 56 =
      eval args (gapArgument.den) := by
  rw [circuit_values args 56 (by decide),table_gapArgument_den]

theorem table_gapExpr_num : table 3 = gapExpr.num := by rfl
theorem value_gapExpr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 3 =
      eval args (gapExpr.num) := by
  rw [circuit_values args 3 (by decide),table_gapExpr_num]

theorem table_gapExpr_den : table 58 = gapExpr.den := by rfl
theorem value_gapExpr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 58 =
      eval args (gapExpr.den) := by
  rw [circuit_values args 58 (by decide),table_gapExpr_den]

theorem table_K0Expr_num : table 60 = K0Expr.num := by rfl
theorem value_K0Expr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 60 =
      eval args (K0Expr.num) := by
  rw [circuit_values args 60 (by decide),table_K0Expr_num]

theorem table_K0Expr_den : table 7 = K0Expr.den := by rfl
theorem value_K0Expr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 7 =
      eval args (K0Expr.den) := by
  rw [circuit_values args 7 (by decide),table_K0Expr_den]

theorem table_g0Expr_num : table 7 = g0Expr.num := by rfl
theorem value_g0Expr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 7 =
      eval args (g0Expr.num) := by
  rw [circuit_values args 7 (by decide),table_g0Expr_num]

theorem table_g0Expr_den : table 62 = g0Expr.den := by rfl
theorem value_g0Expr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 62 =
      eval args (g0Expr.den) := by
  rw [circuit_values args 62 (by decide),table_g0Expr_den]

theorem table_nuExpr_num : table 75 = nuExpr.num := by rfl
theorem value_nuExpr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 75 =
      eval args (nuExpr.num) := by
  rw [circuit_values args 75 (by decide),table_nuExpr_num]

theorem table_nuExpr_den : table 77 = nuExpr.den := by rfl
theorem value_nuExpr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 77 =
      eval args (nuExpr.den) := by
  rw [circuit_values args 77 (by decide),table_nuExpr_den]

theorem table_depthArgument_num : table 79 = depthArgument.num := by rfl
theorem value_depthArgument_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 79 =
      eval args (depthArgument.num) := by
  rw [circuit_values args 79 (by decide),table_depthArgument_num]

theorem table_depthArgument_den : table 7 = depthArgument.den := by rfl
theorem value_depthArgument_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 7 =
      eval args (depthArgument.den) := by
  rw [circuit_values args 7 (by decide),table_depthArgument_den]

theorem table_depthExpr : table 80 = depthExpr := by rfl
theorem value_depthExpr (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 80 =
      eval args (depthExpr) := by
  rw [circuit_values args 80 (by decide),table_depthExpr]

theorem table_roundsExpr : table 81 = roundsExpr := by rfl
theorem value_roundsExpr (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 81 =
      eval args (roundsExpr) := by
  rw [circuit_values args 81 (by decide),table_roundsExpr]

theorem table_gridStepExpr_num : table 83 = gridStepExpr.num := by rfl
theorem value_gridStepExpr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 83 =
      eval args (gridStepExpr.num) := by
  rw [circuit_values args 83 (by decide),table_gridStepExpr_num]

theorem table_gridStepExpr_den : table 84 = gridStepExpr.den := by rfl
theorem value_gridStepExpr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 84 =
      eval args (gridStepExpr.den) := by
  rw [circuit_values args 84 (by decide),table_gridStepExpr_den]

theorem table_blockConditionExpr_num : table 86 = blockConditionExpr.num := by rfl
theorem value_blockConditionExpr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 86 =
      eval args (blockConditionExpr.num) := by
  rw [circuit_values args 86 (by decide),table_blockConditionExpr_num]

theorem table_blockConditionExpr_den : table 87 = blockConditionExpr.den := by rfl
theorem value_blockConditionExpr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 87 =
      eval args (blockConditionExpr.den) := by
  rw [circuit_values args 87 (by decide),table_blockConditionExpr_den]

theorem table_marginExpr_num : table 91 = marginExpr.num := by rfl
theorem value_marginExpr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 91 =
      eval args (marginExpr.num) := by
  rw [circuit_values args 91 (by decide),table_marginExpr_num]

theorem table_marginExpr_den : table 92 = marginExpr.den := by rfl
theorem value_marginExpr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 92 =
      eval args (marginExpr.den) := by
  rw [circuit_values args 92 (by decide),table_marginExpr_den]

theorem table_gridWordArgument_num : table 93 = gridWordArgument.num := by rfl
theorem value_gridWordArgument_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 93 =
      eval args (gridWordArgument.num) := by
  rw [circuit_values args 93 (by decide),table_gridWordArgument_num]

theorem table_gridWordArgument_den : table 87 = gridWordArgument.den := by rfl
theorem value_gridWordArgument_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 87 =
      eval args (gridWordArgument.den) := by
  rw [circuit_values args 87 (by decide),table_gridWordArgument_den]

theorem table_gridWordExpr : table 94 = gridWordExpr := by rfl
theorem value_gridWordExpr (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 94 =
      eval args (gridWordExpr) := by
  rw [circuit_values args 94 (by decide),table_gridWordExpr]

theorem table_globalErrorExpr_num : table 114 = globalErrorExpr.num := by rfl
theorem value_globalErrorExpr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 114 =
      eval args (globalErrorExpr.num) := by
  rw [circuit_values args 114 (by decide),table_globalErrorExpr_num]

theorem table_globalErrorExpr_den : table 116 = globalErrorExpr.den := by rfl
theorem value_globalErrorExpr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 116 =
      eval args (globalErrorExpr.den) := by
  rw [circuit_values args 116 (by decide),table_globalErrorExpr_den]

theorem table_localErrorExpr_num : table 127 = localErrorExpr.num := by rfl
theorem value_localErrorExpr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 127 =
      eval args (localErrorExpr.num) := by
  rw [circuit_values args 127 (by decide),table_localErrorExpr_num]

theorem table_localErrorExpr_den : table 129 = localErrorExpr.den := by rfl
theorem value_localErrorExpr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 129 =
      eval args (localErrorExpr.den) := by
  rw [circuit_values args 129 (by decide),table_localErrorExpr_den]

theorem table_rangeArgument_num : table 130 = rangeArgument.num := by rfl
theorem value_rangeArgument_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 130 =
      eval args (rangeArgument.num) := by
  rw [circuit_values args 130 (by decide),table_rangeArgument_num]

theorem table_rangeArgument_den : table 131 = rangeArgument.den := by rfl
theorem value_rangeArgument_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 131 =
      eval args (rangeArgument.den) := by
  rw [circuit_values args 131 (by decide),table_rangeArgument_den]

theorem table_rangeExpr_num : table 3 = rangeExpr.num := by rfl
theorem value_rangeExpr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 3 =
      eval args (rangeExpr.num) := by
  rw [circuit_values args 3 (by decide),table_rangeExpr_num]

theorem table_rangeExpr_den : table 133 = rangeExpr.den := by rfl
theorem value_rangeExpr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 133 =
      eval args (rangeExpr.den) := by
  rw [circuit_values args 133 (by decide),table_rangeExpr_den]

theorem table_epsilonExpr_num : table 136 = epsilonExpr.num := by rfl
theorem value_epsilonExpr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 136 =
      eval args (epsilonExpr.num) := by
  rw [circuit_values args 136 (by decide),table_epsilonExpr_num]

theorem table_epsilonExpr_den : table 137 = epsilonExpr.den := by rfl
theorem value_epsilonExpr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 137 =
      eval args (epsilonExpr.den) := by
  rw [circuit_values args 137 (by decide),table_epsilonExpr_den]

theorem table_tauExpr_num : table 145 = tauExpr.num := by rfl
theorem value_tauExpr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 145 =
      eval args (tauExpr.num) := by
  rw [circuit_values args 145 (by decide),table_tauExpr_num]

theorem table_tauExpr_den : table 147 = tauExpr.den := by rfl
theorem value_tauExpr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 147 =
      eval args (tauExpr.den) := by
  rw [circuit_values args 147 (by decide),table_tauExpr_den]

theorem table_zetaExpr_num : table 170 = zetaExpr.num := by rfl
theorem value_zetaExpr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 170 =
      eval args (zetaExpr.num) := by
  rw [circuit_values args 170 (by decide),table_zetaExpr_num]

theorem table_zetaExpr_den : table 172 = zetaExpr.den := by rfl
theorem value_zetaExpr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 172 =
      eval args (zetaExpr.den) := by
  rw [circuit_values args 172 (by decide),table_zetaExpr_den]

theorem table_endpointExpr_num : table 3 = endpointExpr.num := by rfl
theorem value_endpointExpr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 3 =
      eval args (endpointExpr.num) := by
  rw [circuit_values args 3 (by decide),table_endpointExpr_num]

theorem table_endpointExpr_den : table 173 = endpointExpr.den := by rfl
theorem value_endpointExpr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 173 =
      eval args (endpointExpr.den) := by
  rw [circuit_values args 173 (by decide),table_endpointExpr_den]

theorem table_wordArgument_num : table 178 = wordArgument.num := by rfl
theorem value_wordArgument_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 178 =
      eval args (wordArgument.num) := by
  rw [circuit_values args 178 (by decide),table_wordArgument_num]

theorem table_wordArgument_den : table 179 = wordArgument.den := by rfl
theorem value_wordArgument_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 179 =
      eval args (wordArgument.den) := by
  rw [circuit_values args 179 (by decide),table_wordArgument_den]

theorem table_wordExpr : table 180 = wordExpr := by rfl
theorem value_wordExpr (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 180 =
      eval args (wordExpr) := by
  rw [circuit_values args 180 (by decide),table_wordExpr]

theorem table_seriesArgument_num : table 187 = seriesArgument.num := by rfl
theorem value_seriesArgument_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 187 =
      eval args (seriesArgument.num) := by
  rw [circuit_values args 187 (by decide),table_seriesArgument_num]

theorem table_seriesArgument_den : table 188 = seriesArgument.den := by rfl
theorem value_seriesArgument_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 188 =
      eval args (seriesArgument.den) := by
  rw [circuit_values args 188 (by decide),table_seriesArgument_den]

theorem table_seriesExpr : table 190 = seriesExpr := by rfl
theorem value_seriesExpr (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 190 =
      eval args (seriesExpr) := by
  rw [circuit_values args 190 (by decide),table_seriesExpr]

theorem table_signBoundExpr_num : table 192 = signBoundExpr.num := by rfl
theorem value_signBoundExpr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 192 =
      eval args (signBoundExpr.num) := by
  rw [circuit_values args 192 (by decide),table_signBoundExpr_num]

theorem table_signBoundExpr_den : table 193 = signBoundExpr.den := by rfl
theorem value_signBoundExpr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 193 =
      eval args (signBoundExpr.den) := by
  rw [circuit_values args 193 (by decide),table_signBoundExpr_den]

theorem table_signThresholdArgument_num : table 195 = signThresholdArgument.num := by rfl
theorem value_signThresholdArgument_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 195 =
      eval args (signThresholdArgument.num) := by
  rw [circuit_values args 195 (by decide),table_signThresholdArgument_num]

theorem table_signThresholdArgument_den : table 196 = signThresholdArgument.den := by rfl
theorem value_signThresholdArgument_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 196 =
      eval args (signThresholdArgument.den) := by
  rw [circuit_values args 196 (by decide),table_signThresholdArgument_den]

theorem table_signThresholdExpr : table 197 = signThresholdExpr := by rfl
theorem value_signThresholdExpr (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 197 =
      eval args (signThresholdExpr) := by
  rw [circuit_values args 197 (by decide),table_signThresholdExpr]

theorem table_newtonArgument_num : table 198 = newtonArgument.num := by rfl
theorem value_newtonArgument_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 198 =
      eval args (newtonArgument.num) := by
  rw [circuit_values args 198 (by decide),table_newtonArgument_num]

theorem table_newtonArgument_den : table 199 = newtonArgument.den := by rfl
theorem value_newtonArgument_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 199 =
      eval args (newtonArgument.den) := by
  rw [circuit_values args 199 (by decide),table_newtonArgument_den]

theorem table_newtonExpr : table 200 = newtonExpr := by rfl
theorem value_newtonExpr (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 200 =
      eval args (newtonExpr) := by
  rw [circuit_values args 200 (by decide),table_newtonExpr]

theorem table_accuracyExpr_0_Fin_10_num : table 7 = (accuracyExpr (0 : Fin 10)).num := by rfl
theorem value_accuracyExpr_0_Fin_10_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 7 =
      eval args ((accuracyExpr (0 : Fin 10)).num) := by
  rw [circuit_values args 7 (by decide),table_accuracyExpr_0_Fin_10_num]

theorem table_accuracyExpr_0_Fin_10_den : table 148 = (accuracyExpr (0 : Fin 10)).den := by rfl
theorem value_accuracyExpr_0_Fin_10_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 148 =
      eval args ((accuracyExpr (0 : Fin 10)).den) := by
  rw [circuit_values args 148 (by decide),table_accuracyExpr_0_Fin_10_den]

theorem table_accuracyExpr_1_Fin_10_num : table 209 = (accuracyExpr (1 : Fin 10)).num := by rfl
theorem value_accuracyExpr_1_Fin_10_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 209 =
      eval args ((accuracyExpr (1 : Fin 10)).num) := by
  rw [circuit_values args 209 (by decide),table_accuracyExpr_1_Fin_10_num]

theorem table_accuracyExpr_1_Fin_10_den : table 210 = (accuracyExpr (1 : Fin 10)).den := by rfl
theorem value_accuracyExpr_1_Fin_10_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 210 =
      eval args ((accuracyExpr (1 : Fin 10)).den) := by
  rw [circuit_values args 210 (by decide),table_accuracyExpr_1_Fin_10_den]

theorem table_accuracyExpr_2_Fin_10_num : table 214 = (accuracyExpr (2 : Fin 10)).num := by rfl
theorem value_accuracyExpr_2_Fin_10_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 214 =
      eval args ((accuracyExpr (2 : Fin 10)).num) := by
  rw [circuit_values args 214 (by decide),table_accuracyExpr_2_Fin_10_num]

theorem table_accuracyExpr_2_Fin_10_den : table 215 = (accuracyExpr (2 : Fin 10)).den := by rfl
theorem value_accuracyExpr_2_Fin_10_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 215 =
      eval args ((accuracyExpr (2 : Fin 10)).den) := by
  rw [circuit_values args 215 (by decide),table_accuracyExpr_2_Fin_10_den]

theorem table_accuracyExpr_3_Fin_10_num : table 218 = (accuracyExpr (3 : Fin 10)).num := by rfl
theorem value_accuracyExpr_3_Fin_10_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 218 =
      eval args ((accuracyExpr (3 : Fin 10)).num) := by
  rw [circuit_values args 218 (by decide),table_accuracyExpr_3_Fin_10_num]

theorem table_accuracyExpr_3_Fin_10_den : table 219 = (accuracyExpr (3 : Fin 10)).den := by rfl
theorem value_accuracyExpr_3_Fin_10_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 219 =
      eval args ((accuracyExpr (3 : Fin 10)).den) := by
  rw [circuit_values args 219 (by decide),table_accuracyExpr_3_Fin_10_den]

theorem table_accuracyExpr_4_Fin_10_num : table 29 = (accuracyExpr (4 : Fin 10)).num := by rfl
theorem value_accuracyExpr_4_Fin_10_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 29 =
      eval args ((accuracyExpr (4 : Fin 10)).num) := by
  rw [circuit_values args 29 (by decide),table_accuracyExpr_4_Fin_10_num]

theorem table_accuracyExpr_4_Fin_10_den : table 222 = (accuracyExpr (4 : Fin 10)).den := by rfl
theorem value_accuracyExpr_4_Fin_10_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 222 =
      eval args ((accuracyExpr (4 : Fin 10)).den) := by
  rw [circuit_values args 222 (by decide),table_accuracyExpr_4_Fin_10_den]

theorem table_accuracyExpr_5_Fin_10_num : table 225 = (accuracyExpr (5 : Fin 10)).num := by rfl
theorem value_accuracyExpr_5_Fin_10_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 225 =
      eval args ((accuracyExpr (5 : Fin 10)).num) := by
  rw [circuit_values args 225 (by decide),table_accuracyExpr_5_Fin_10_num]

theorem table_accuracyExpr_5_Fin_10_den : table 226 = (accuracyExpr (5 : Fin 10)).den := by rfl
theorem value_accuracyExpr_5_Fin_10_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 226 =
      eval args ((accuracyExpr (5 : Fin 10)).den) := by
  rw [circuit_values args 226 (by decide),table_accuracyExpr_5_Fin_10_den]

theorem table_accuracyExpr_6_Fin_10_num : table 232 = (accuracyExpr (6 : Fin 10)).num := by rfl
theorem value_accuracyExpr_6_Fin_10_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 232 =
      eval args ((accuracyExpr (6 : Fin 10)).num) := by
  rw [circuit_values args 232 (by decide),table_accuracyExpr_6_Fin_10_num]

theorem table_accuracyExpr_6_Fin_10_den : table 233 = (accuracyExpr (6 : Fin 10)).den := by rfl
theorem value_accuracyExpr_6_Fin_10_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 233 =
      eval args ((accuracyExpr (6 : Fin 10)).den) := by
  rw [circuit_values args 233 (by decide),table_accuracyExpr_6_Fin_10_den]

theorem table_accuracyExpr_7_Fin_10_num : table 240 = (accuracyExpr (7 : Fin 10)).num := by rfl
theorem value_accuracyExpr_7_Fin_10_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 240 =
      eval args ((accuracyExpr (7 : Fin 10)).num) := by
  rw [circuit_values args 240 (by decide),table_accuracyExpr_7_Fin_10_num]

theorem table_accuracyExpr_7_Fin_10_den : table 241 = (accuracyExpr (7 : Fin 10)).den := by rfl
theorem value_accuracyExpr_7_Fin_10_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 241 =
      eval args ((accuracyExpr (7 : Fin 10)).den) := by
  rw [circuit_values args 241 (by decide),table_accuracyExpr_7_Fin_10_den]

theorem table_accuracyExpr_8_Fin_10_num : table 254 = (accuracyExpr (8 : Fin 10)).num := by rfl
theorem value_accuracyExpr_8_Fin_10_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 254 =
      eval args ((accuracyExpr (8 : Fin 10)).num) := by
  rw [circuit_values args 254 (by decide),table_accuracyExpr_8_Fin_10_num]

theorem table_accuracyExpr_8_Fin_10_den : table 255 = (accuracyExpr (8 : Fin 10)).den := by rfl
theorem value_accuracyExpr_8_Fin_10_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 255 =
      eval args ((accuracyExpr (8 : Fin 10)).den) := by
  rw [circuit_values args 255 (by decide),table_accuracyExpr_8_Fin_10_den]

theorem table_accuracyExpr_9_Fin_10_num : table 265 = (accuracyExpr (9 : Fin 10)).num := by rfl
theorem value_accuracyExpr_9_Fin_10_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 265 =
      eval args ((accuracyExpr (9 : Fin 10)).num) := by
  rw [circuit_values args 265 (by decide),table_accuracyExpr_9_Fin_10_num]

theorem table_accuracyExpr_9_Fin_10_den : table 266 = (accuracyExpr (9 : Fin 10)).den := by rfl
theorem value_accuracyExpr_9_Fin_10_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 266 =
      eval args ((accuracyExpr (9 : Fin 10)).den) := by
  rw [circuit_values args 266 (by decide),table_accuracyExpr_9_Fin_10_den]

theorem table_minimumAccuracyExpr_num : table 318 = minimumAccuracyExpr.num := by rfl
theorem value_minimumAccuracyExpr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 318 =
      eval args (minimumAccuracyExpr.num) := by
  rw [circuit_values args 318 (by decide),table_minimumAccuracyExpr_num]

theorem table_minimumAccuracyExpr_den : table 320 = minimumAccuracyExpr.den := by rfl
theorem value_minimumAccuracyExpr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 320 =
      eval args (minimumAccuracyExpr.den) := by
  rw [circuit_values args 320 (by decide),table_minimumAccuracyExpr_den]

theorem table_kernelArgument_num : table 326 = kernelArgument.num := by rfl
theorem value_kernelArgument_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 326 =
      eval args (kernelArgument.num) := by
  rw [circuit_values args 326 (by decide),table_kernelArgument_num]

theorem table_kernelArgument_den : table 327 = kernelArgument.den := by rfl
theorem value_kernelArgument_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 327 =
      eval args (kernelArgument.den) := by
  rw [circuit_values args 327 (by decide),table_kernelArgument_den]

theorem table_kernelBitsExpr : table 328 = kernelBitsExpr := by rfl
theorem value_kernelBitsExpr (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 328 =
      eval args (kernelBitsExpr) := by
  rw [circuit_values args 328 (by decide),table_kernelBitsExpr]

theorem table_samplerArgument_num : table 338 = samplerArgument.num := by rfl
theorem value_samplerArgument_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 338 =
      eval args (samplerArgument.num) := by
  rw [circuit_values args 338 (by decide),table_samplerArgument_num]

theorem table_samplerArgument_den : table 339 = samplerArgument.den := by rfl
theorem value_samplerArgument_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 339 =
      eval args (samplerArgument.den) := by
  rw [circuit_values args 339 (by decide),table_samplerArgument_den]

theorem table_samplerBitsExpr : table 340 = samplerBitsExpr := by rfl
theorem value_samplerBitsExpr (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 340 =
      eval args (samplerBitsExpr) := by
  rw [circuit_values args 340 (by decide),table_samplerBitsExpr]

theorem table_coefficientArgument_num : table 344 = coefficientArgument.num := by rfl
theorem value_coefficientArgument_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 344 =
      eval args (coefficientArgument.num) := by
  rw [circuit_values args 344 (by decide),table_coefficientArgument_num]

theorem table_coefficientArgument_den : table 345 = coefficientArgument.den := by rfl
theorem value_coefficientArgument_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 345 =
      eval args (coefficientArgument.den) := by
  rw [circuit_values args 345 (by decide),table_coefficientArgument_den]

theorem table_coefficientBitsExpr : table 348 = coefficientBitsExpr := by rfl
theorem value_coefficientBitsExpr (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 348 =
      eval args (coefficientBitsExpr) := by
  rw [circuit_values args 348 (by decide),table_coefficientBitsExpr]

theorem table_precisionExpr : table 359 = precisionExpr := by rfl
theorem value_precisionExpr (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 359 =
      eval args (precisionExpr) := by
  rw [circuit_values args 359 (by decide),table_precisionExpr]

theorem table_magnitudeExpr_0_Fin_14_num : table 360 = (magnitudeExpr (0 : Fin 14)).num := by rfl
theorem value_magnitudeExpr_0_Fin_14_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 360 =
      eval args ((magnitudeExpr (0 : Fin 14)).num) := by
  rw [circuit_values args 360 (by decide),table_magnitudeExpr_0_Fin_14_num]

theorem table_magnitudeExpr_0_Fin_14_den : table 3 = (magnitudeExpr (0 : Fin 14)).den := by rfl
theorem value_magnitudeExpr_0_Fin_14_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 3 =
      eval args ((magnitudeExpr (0 : Fin 14)).den) := by
  rw [circuit_values args 3 (by decide),table_magnitudeExpr_0_Fin_14_den]

theorem table_magnitudeExpr_1_Fin_14_num : table 361 = (magnitudeExpr (1 : Fin 14)).num := by rfl
theorem value_magnitudeExpr_1_Fin_14_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 361 =
      eval args ((magnitudeExpr (1 : Fin 14)).num) := by
  rw [circuit_values args 361 (by decide),table_magnitudeExpr_1_Fin_14_num]

theorem table_magnitudeExpr_1_Fin_14_den : table 362 = (magnitudeExpr (1 : Fin 14)).den := by rfl
theorem value_magnitudeExpr_1_Fin_14_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 362 =
      eval args ((magnitudeExpr (1 : Fin 14)).den) := by
  rw [circuit_values args 362 (by decide),table_magnitudeExpr_1_Fin_14_den]

theorem table_magnitudeExpr_2_Fin_14_num : table 0 = (magnitudeExpr (2 : Fin 14)).num := by rfl
theorem value_magnitudeExpr_2_Fin_14_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 0 =
      eval args ((magnitudeExpr (2 : Fin 14)).num) := by
  rw [circuit_values args 0 (by decide),table_magnitudeExpr_2_Fin_14_num]

theorem table_magnitudeExpr_2_Fin_14_den : table 3 = (magnitudeExpr (2 : Fin 14)).den := by rfl
theorem value_magnitudeExpr_2_Fin_14_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 3 =
      eval args ((magnitudeExpr (2 : Fin 14)).den) := by
  rw [circuit_values args 3 (by decide),table_magnitudeExpr_2_Fin_14_den]

theorem table_magnitudeExpr_3_Fin_14_num : table 86 = (magnitudeExpr (3 : Fin 14)).num := by rfl
theorem value_magnitudeExpr_3_Fin_14_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 86 =
      eval args ((magnitudeExpr (3 : Fin 14)).num) := by
  rw [circuit_values args 86 (by decide),table_magnitudeExpr_3_Fin_14_num]

theorem table_magnitudeExpr_3_Fin_14_den : table 87 = (magnitudeExpr (3 : Fin 14)).den := by rfl
theorem value_magnitudeExpr_3_Fin_14_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 87 =
      eval args ((magnitudeExpr (3 : Fin 14)).den) := by
  rw [circuit_values args 87 (by decide),table_magnitudeExpr_3_Fin_14_den]

theorem table_magnitudeExpr_4_Fin_14_num : table 192 = (magnitudeExpr (4 : Fin 14)).num := by rfl
theorem value_magnitudeExpr_4_Fin_14_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 192 =
      eval args ((magnitudeExpr (4 : Fin 14)).num) := by
  rw [circuit_values args 192 (by decide),table_magnitudeExpr_4_Fin_14_num]

theorem table_magnitudeExpr_4_Fin_14_den : table 193 = (magnitudeExpr (4 : Fin 14)).den := by rfl
theorem value_magnitudeExpr_4_Fin_14_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 193 =
      eval args ((magnitudeExpr (4 : Fin 14)).den) := by
  rw [circuit_values args 193 (by decide),table_magnitudeExpr_4_Fin_14_den]

theorem table_magnitudeExpr_5_Fin_14_num : table 20 = (magnitudeExpr (5 : Fin 14)).num := by rfl
theorem value_magnitudeExpr_5_Fin_14_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 20 =
      eval args ((magnitudeExpr (5 : Fin 14)).num) := by
  rw [circuit_values args 20 (by decide),table_magnitudeExpr_5_Fin_14_num]

theorem table_magnitudeExpr_5_Fin_14_den : table 7 = (magnitudeExpr (5 : Fin 14)).den := by rfl
theorem value_magnitudeExpr_5_Fin_14_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 7 =
      eval args ((magnitudeExpr (5 : Fin 14)).den) := by
  rw [circuit_values args 7 (by decide),table_magnitudeExpr_5_Fin_14_den]

theorem table_magnitudeExpr_6_Fin_14_num : table 77 = (magnitudeExpr (6 : Fin 14)).num := by rfl
theorem value_magnitudeExpr_6_Fin_14_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 77 =
      eval args ((magnitudeExpr (6 : Fin 14)).num) := by
  rw [circuit_values args 77 (by decide),table_magnitudeExpr_6_Fin_14_num]

theorem table_magnitudeExpr_6_Fin_14_den : table 75 = (magnitudeExpr (6 : Fin 14)).den := by rfl
theorem value_magnitudeExpr_6_Fin_14_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 75 =
      eval args ((magnitudeExpr (6 : Fin 14)).den) := by
  rw [circuit_values args 75 (by decide),table_magnitudeExpr_6_Fin_14_den]

theorem table_magnitudeExpr_7_Fin_14_num : table 92 = (magnitudeExpr (7 : Fin 14)).num := by rfl
theorem value_magnitudeExpr_7_Fin_14_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 92 =
      eval args ((magnitudeExpr (7 : Fin 14)).num) := by
  rw [circuit_values args 92 (by decide),table_magnitudeExpr_7_Fin_14_num]

theorem table_magnitudeExpr_7_Fin_14_den : table 91 = (magnitudeExpr (7 : Fin 14)).den := by rfl
theorem value_magnitudeExpr_7_Fin_14_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 91 =
      eval args ((magnitudeExpr (7 : Fin 14)).den) := by
  rw [circuit_values args 91 (by decide),table_magnitudeExpr_7_Fin_14_den]

theorem table_magnitudeExpr_8_Fin_14_num : table 133 = (magnitudeExpr (8 : Fin 14)).num := by rfl
theorem value_magnitudeExpr_8_Fin_14_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 133 =
      eval args ((magnitudeExpr (8 : Fin 14)).num) := by
  rw [circuit_values args 133 (by decide),table_magnitudeExpr_8_Fin_14_num]

theorem table_magnitudeExpr_8_Fin_14_den : table 3 = (magnitudeExpr (8 : Fin 14)).den := by rfl
theorem value_magnitudeExpr_8_Fin_14_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 3 =
      eval args ((magnitudeExpr (8 : Fin 14)).den) := by
  rw [circuit_values args 3 (by decide),table_magnitudeExpr_8_Fin_14_den]

theorem table_magnitudeExpr_9_Fin_14_num : table 172 = (magnitudeExpr (9 : Fin 14)).num := by rfl
theorem value_magnitudeExpr_9_Fin_14_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 172 =
      eval args ((magnitudeExpr (9 : Fin 14)).num) := by
  rw [circuit_values args 172 (by decide),table_magnitudeExpr_9_Fin_14_num]

theorem table_magnitudeExpr_9_Fin_14_den : table 170 = (magnitudeExpr (9 : Fin 14)).den := by rfl
theorem value_magnitudeExpr_9_Fin_14_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 170 =
      eval args ((magnitudeExpr (9 : Fin 14)).den) := by
  rw [circuit_values args 170 (by decide),table_magnitudeExpr_9_Fin_14_den]

theorem table_magnitudeExpr_10_Fin_14_num : table 147 = (magnitudeExpr (10 : Fin 14)).num := by rfl
theorem value_magnitudeExpr_10_Fin_14_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 147 =
      eval args ((magnitudeExpr (10 : Fin 14)).num) := by
  rw [circuit_values args 147 (by decide),table_magnitudeExpr_10_Fin_14_num]

theorem table_magnitudeExpr_10_Fin_14_den : table 145 = (magnitudeExpr (10 : Fin 14)).den := by rfl
theorem value_magnitudeExpr_10_Fin_14_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 145 =
      eval args ((magnitudeExpr (10 : Fin 14)).den) := by
  rw [circuit_values args 145 (by decide),table_magnitudeExpr_10_Fin_14_den]

theorem table_magnitudeExpr_11_Fin_14_num : table 129 = (magnitudeExpr (11 : Fin 14)).num := by rfl
theorem value_magnitudeExpr_11_Fin_14_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 129 =
      eval args ((magnitudeExpr (11 : Fin 14)).num) := by
  rw [circuit_values args 129 (by decide),table_magnitudeExpr_11_Fin_14_num]

theorem table_magnitudeExpr_11_Fin_14_den : table 127 = (magnitudeExpr (11 : Fin 14)).den := by rfl
theorem value_magnitudeExpr_11_Fin_14_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 127 =
      eval args ((magnitudeExpr (11 : Fin 14)).den) := by
  rw [circuit_values args 127 (by decide),table_magnitudeExpr_11_Fin_14_den]

theorem table_magnitudeExpr_12_Fin_14_num : table 81 = (magnitudeExpr (12 : Fin 14)).num := by rfl
theorem value_magnitudeExpr_12_Fin_14_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 81 =
      eval args ((magnitudeExpr (12 : Fin 14)).num) := by
  rw [circuit_values args 81 (by decide),table_magnitudeExpr_12_Fin_14_num]

theorem table_magnitudeExpr_12_Fin_14_den : table 3 = (magnitudeExpr (12 : Fin 14)).den := by rfl
theorem value_magnitudeExpr_12_Fin_14_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 3 =
      eval args ((magnitudeExpr (12 : Fin 14)).den) := by
  rw [circuit_values args 3 (by decide),table_magnitudeExpr_12_Fin_14_den]

theorem table_magnitudeExpr_13_Fin_14_num : table 190 = (magnitudeExpr (13 : Fin 14)).num := by rfl
theorem value_magnitudeExpr_13_Fin_14_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 190 =
      eval args ((magnitudeExpr (13 : Fin 14)).num) := by
  rw [circuit_values args 190 (by decide),table_magnitudeExpr_13_Fin_14_num]

theorem table_magnitudeExpr_13_Fin_14_den : table 3 = (magnitudeExpr (13 : Fin 14)).den := by rfl
theorem value_magnitudeExpr_13_Fin_14_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 3 =
      eval args ((magnitudeExpr (13 : Fin 14)).den) := by
  rw [circuit_values args 3 (by decide),table_magnitudeExpr_13_Fin_14_den]

theorem table_magnitudeBaseExpr_num : table 437 = magnitudeBaseExpr.num := by rfl
theorem value_magnitudeBaseExpr_num (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 437 =
      eval args (magnitudeBaseExpr.num) := by
  rw [circuit_values args 437 (by decide),table_magnitudeBaseExpr_num]

theorem table_magnitudeBaseExpr_den : table 439 = magnitudeBaseExpr.den := by rfl
theorem value_magnitudeBaseExpr_den (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 439 =
      eval args (magnitudeBaseExpr.den) := by
  rw [circuit_values args 439 (by decide),table_magnitudeBaseExpr_den]

theorem table_magnitudeExponentExpr : table 440 = magnitudeExponentExpr := by rfl
theorem value_magnitudeExponentExpr (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) 440 =
      eval args (magnitudeExponentExpr) := by
  rw [circuit_values args 440 (by decide),table_magnitudeExponentExpr]

end SchurFormal.NativeSchedule.Circuit
