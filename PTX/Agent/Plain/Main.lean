import Agent.Plain.Spec
import Agent.Plain.KernelB
import Agent.Plain.Helper

theorem plainGemm_terminates : TerminatesA := by
  --- AGENT
  exact plainGemm_terminates'
  --- AGENT

theorem plainGemm_equiv : Equivalent plainGemmB := by
  --- AGENT
  intro n ar start
  exact ⟨⟨fun _ => (OPT.simB ar).terminatesB start ((certA ar).terminates start),
      fun _ => (certA ar).terminates start⟩,
    fun out => (OPT.simB ar).output_iff start ((certA ar).terminates start) out⟩
  --- AGENT

theorem plainGemmB_terminates : TerminatesB plainGemmB := by
  --- AGENT
  exact fun ar _ start => (OPT.simB ar).terminatesB start ((certA ar).terminates start)
  --- AGENT
