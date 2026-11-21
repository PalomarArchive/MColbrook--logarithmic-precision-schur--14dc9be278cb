module
public import Schur.FiniteFamilyLayout
public import Schur.NativeScheduleCircuitProgramValues
public import Schur.NativePowerTwoBounds
public import Schur.SamplerConstantPrep
public import Schur.OutputAssemblyBounds
public import Schur.InitialFormationControl
public import Schur.GridOffsetsKernel
public import Schur.RootInitializationBounds
public import Schur.BFSActualPrograms
public import Schur.BFSRepeatControls
public section
namespace SchurFormal.MainVM
open Operational NativeSchedule.Circuit
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

structure ReturnRoutine where
  program:Program
  returnPC:Fin (program.extraLabels+1)
  returnBase:Fin (program.extraNaturals+3)
  returnCode:program.code returnPC=.halt returnBase

@[expose] noncomputable def mainRoutine (i:Fin 11):ReturnRoutine:=
  match i.val with
  | 0=>⟨parameterEvaluator.program,parameterEvaluator.returnPC,0,parameterEvaluator.returnCode⟩
  | 1|2|3=>⟨PowerTwoVM.powerProgram,7,5,rfl⟩
  | 4=>⟨SamplerEntryVM.constantPrepProgram,410,0,
      SamplerEntryVM.entry_control_code _ 410 (by decide)⟩
  | 5=>⟨OutputAssemblyVM.outputProgram,250,36,OutputAssemblyVM.output_code_250⟩
  | 6=>⟨InitialFormationVM.formationProgram,900,0,InitialFormationVM.formation_code_900⟩
  | 7=>⟨GridOffsetsVM.gridProgram,60,24,GridOffsetsVM.grid_code_60⟩
  | 8=>⟨RootInitializationVM.rootProgram,99,35,RootInitializationVM.root_code_99⟩
  | 9=>⟨BFSLevelVM.actualSubdivisionProgram,BFSRepeatVM.repeatLabel _ 19 (by decide),30,
      BFSRepeatVM.repeat_code_19 _⟩
  | _=>⟨OutputAssemblyVM.outputProgram,250,36,OutputAssemblyVM.output_code_250⟩

@[expose] noncomputable def mainSources (i:Fin 11):Program:=(mainRoutine i).program
@[expose] noncomputable def mainShape:ProgramShape:=familyShape mainSources
instance mainShape_realRegisters:NeZero mainShape.realRegisters:=⟨by
  change familyRealCount mainSources+512≠0
  omega⟩
instance mainShape_literals:NeZero mainShape.literals:=⟨by
  have h:0<mainShape.literals:=by
    have hx:=(familyLiteralMap mainSources (5:Fin 11) (0:Fin 2)).isLt
    change (familyLiteralMap mainSources (5:Fin 11) (0:Fin 2)).val<mainShape.literals at hx
    omega
  omega⟩

@[expose] noncomputable def mainN (i:Fin 512):Fin (mainShape.extraNaturals+3):=
  ⟨i.val,by have:=i.isLt;change i.val<familyNaturalCount mainSources+2048+3;omega⟩
@[expose] noncomputable def mainR (i:Fin 256):Fin mainShape.realRegisters:=
  ⟨i.val,by have:=i.isLt;change i.val<familyRealCount mainSources+512;omega⟩
@[expose] noncomputable def cacheN (i:Fin 1024):Fin (mainShape.extraNaturals+3):=
  ⟨familyNaturalCount mainSources+512+i.val,by
    have:=i.isLt;change familyNaturalCount mainSources+512+i.val<familyNaturalCount mainSources+2048+3;omega⟩
@[expose] noncomputable def cacheR (i:Fin 128):Fin mainShape.realRegisters:=
  ⟨familyRealCount mainSources+256+i.val,by
    have:=i.isLt;change familyRealCount mainSources+256+i.val<familyRealCount mainSources+512;omega⟩
@[expose] noncomputable def mainPC (i:Fin 1024):Fin (mainShape.extraLabels+1):=
  ⟨i.val,by have:=i.isLt;change i.val<1024+11*familyLabelWidth mainSources+1;omega⟩
@[expose] noncomputable def mainLiteral (i:Fin 5):Fin mainShape.literals:=
  familyLiteralMap mainSources (4:Fin 11) i
@[expose] noncomputable def mainEntry (i:Fin 11):Fin (mainShape.extraLabels+1):=
  ⟨familyLabelStart mainSources i,by
    have:=family_label_fits mainSources i
    change familyLabelStart mainSources i<1024+11*familyLabelWidth mainSources+1
    change familyLabelStart mainSources i+((mainSources i).extraLabels+1)≤1024+11*familyLabelWidth mainSources+1 at this
    omega⟩
@[expose] def mainContinuation (i:Fin 11):Fin 1024:=
  match i.val with
  | 0=>1 | 1=>450 | 2=>456 | 3=>464 | 4=>470 | 5=>550
  | 6=>620 | 7=>680 | 8=>720 | 9=>850 | _=>950
@[expose] noncomputable def mainBlock (i:Fin 11):FiniteBlock mainShape:=
  familyBlock mainSources i (mainRoutine i).returnPC (mainRoutine i).returnBase
    (mainRoutine i).returnCode (mainPC (mainContinuation i))
@[expose] noncomputable def mainBlocks:List (FiniteBlock mainShape):=
  [mainBlock 0,mainBlock 1,mainBlock 2,mainBlock 3,mainBlock 4,mainBlock 5,
    mainBlock 6,mainBlock 7,mainBlock 8,mainBlock 9,mainBlock 10]

theorem main_block_constants (i:Fin 11) (j:Fin (mainSources i).literals):
    familyConstants mainSources ((mainBlock i).literals j)=(mainSources i).constants j:=
  family_literal_constants mainSources i j

theorem main_cache_n_outside (i:Fin 11) (r:Fin ((mainSources i).extraNaturals+3)) (c:Fin 1024):
    ((mainBlock i).naturals r).val<(cacheN c).val:=by
  have hr:r.val<(mainSources i).extraNaturals+3:=r.isLt
  have h:(mainSources i).extraNaturals+3≤familyNaturalCount mainSources:=
    Finset.single_le_sum (f:=fun j:Fin 11=>(mainSources j).extraNaturals+3)
      (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  change 0+r.val<familyNaturalCount mainSources+512+c.val
  omega

theorem main_cache_r_outside (i:Fin 11) (r:Fin (mainSources i).realRegisters) (c:Fin 128):
    ((mainBlock i).reals r).val<(cacheR c).val:=by
  have hr:=r.isLt
  have h:(mainSources i).realRegisters≤familyRealCount mainSources:=
    Finset.single_le_sum (f:=fun j:Fin 11=>(mainSources j).realRegisters)
      (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  change 0+r.val<familyRealCount mainSources+256+c.val
  omega

end SchurFormal.MainVM
