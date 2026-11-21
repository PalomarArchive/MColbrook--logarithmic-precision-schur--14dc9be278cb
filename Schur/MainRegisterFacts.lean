module
public import Schur.MainProgramBasic
public section
namespace SchurFormal.MainVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536

theorem mainN_injective:Function.Injective mainN:=by
  intro i j he
  have hv:=congrArg Fin.val he
  change i.val=j.val at hv
  exact Fin.ext hv
theorem mainR_injective:Function.Injective mainR:=by
  intro i j he
  have hv:=congrArg Fin.val he
  change i.val=j.val at hv
  exact Fin.ext hv
theorem cacheR_injective:Function.Injective cacheR:=by
  intro i j he
  have hv:=congrArg Fin.val he
  change familyRealCount mainSources+256+i.val=familyRealCount mainSources+256+j.val at hv
  exact Fin.ext (by omega)
theorem mainR_ne_cacheR (i:Fin 256) (j:Fin 128):mainR i≠cacheR j:=by
  intro he
  have hv:=congrArg Fin.val he
  change i.val=familyRealCount mainSources+256+j.val at hv
  have:=i.isLt
  omega
theorem cacheR_ne_mainR (j:Fin 128) (i:Fin 256):cacheR j≠mainR i:=Ne.symm (mainR_ne_cacheR i j)
theorem mainN_ne_cacheN (i:Fin 512) (j:Fin 1024):mainN i≠cacheN j:=by
  intro he
  have hv:=congrArg Fin.val he
  change i.val=familyNaturalCount mainSources+512+j.val at hv
  have:=i.isLt
  omega
theorem cacheN_ne_mainN (j:Fin 1024) (i:Fin 512):cacheN j≠mainN i:=Ne.symm (mainN_ne_cacheN i j)

end SchurFormal.MainVM
