import NES.Proof.DepSound

/-! # The dependency table, opcode by opcode

Written by `scripts/gen_dep.py`. -/

-- One proof at a time: checked side by side, the proofs need more threads than a small
-- build machine gives.
set_option Elab.async false

namespace NES

theorem Dep.good_ora_indX : ∀ d, Dep.forMode .ora .indX = some d → d.Good (Cpu.bodyOf .ora .indX) := by dep_good
theorem Dep.good_nop_zero : ∀ d, Dep.forMode .nop .zero = some d → d.Good (Cpu.bodyOf .nop .zero) := by dep_good
theorem Dep.good_ora_zero : ∀ d, Dep.forMode .ora .zero = some d → d.Good (Cpu.bodyOf .ora .zero) := by dep_good
theorem Dep.good_aslMemory_zero : ∀ d, Dep.forMode .aslMemory .zero = some d → d.Good (Cpu.bodyOf .aslMemory .zero) := by dep_good
theorem Dep.good_php_imp : ∀ d, Dep.forMode .php .imp = some d → d.Good (Cpu.bodyOf .php .imp) := by dep_good
theorem Dep.good_ora_imm : ∀ d, Dep.forMode .ora .imm = some d → d.Good (Cpu.bodyOf .ora .imm) := by dep_good
theorem Dep.good_aslAcc_acc : ∀ d, Dep.forMode .aslAcc .acc = some d → d.Good (Cpu.bodyOf .aslAcc .acc) := by dep_good
theorem Dep.good_nop_abs : ∀ d, Dep.forMode .nop .abs = some d → d.Good (Cpu.bodyOf .nop .abs) := by dep_good
theorem Dep.good_ora_abs : ∀ d, Dep.forMode .ora .abs = some d → d.Good (Cpu.bodyOf .ora .abs) := by dep_good
theorem Dep.good_aslMemory_abs : ∀ d, Dep.forMode .aslMemory .abs = some d → d.Good (Cpu.bodyOf .aslMemory .abs) := by dep_good
theorem Dep.good_bpl_rel : ∀ d, Dep.forMode .bpl .rel = some d → d.Good (Cpu.bodyOf .bpl .rel) := by dep_good
theorem Dep.good_ora_indY : ∀ d, Dep.forMode .ora .indY = some d → d.Good (Cpu.bodyOf .ora .indY) := by dep_good
theorem Dep.good_nop_zeroX : ∀ d, Dep.forMode .nop .zeroX = some d → d.Good (Cpu.bodyOf .nop .zeroX) := by dep_good
theorem Dep.good_ora_zeroX : ∀ d, Dep.forMode .ora .zeroX = some d → d.Good (Cpu.bodyOf .ora .zeroX) := by dep_good
theorem Dep.good_aslMemory_zeroX : ∀ d, Dep.forMode .aslMemory .zeroX = some d → d.Good (Cpu.bodyOf .aslMemory .zeroX) := by dep_good
theorem Dep.good_clc_imp : ∀ d, Dep.forMode .clc .imp = some d → d.Good (Cpu.bodyOf .clc .imp) := by dep_good
theorem Dep.good_ora_absY : ∀ d, Dep.forMode .ora .absY = some d → d.Good (Cpu.bodyOf .ora .absY) := by dep_good
theorem Dep.good_nop_imp : ∀ d, Dep.forMode .nop .imp = some d → d.Good (Cpu.bodyOf .nop .imp) := by dep_good
theorem Dep.good_nop_absX : ∀ d, Dep.forMode .nop .absX = some d → d.Good (Cpu.bodyOf .nop .absX) := by dep_good
theorem Dep.good_ora_absX : ∀ d, Dep.forMode .ora .absX = some d → d.Good (Cpu.bodyOf .ora .absX) := by dep_good
theorem Dep.good_aslMemory_absXW : ∀ d, Dep.forMode .aslMemory .absXW = some d → d.Good (Cpu.bodyOf .aslMemory .absXW) := by dep_good
theorem Dep.good_jsr_other : ∀ d, Dep.forMode .jsr .other = some d → d.Good (Cpu.bodyOf .jsr .other) := by dep_good
theorem Dep.good_and_indX : ∀ d, Dep.forMode .and .indX = some d → d.Good (Cpu.bodyOf .and .indX) := by dep_good
theorem Dep.good_bit_zero : ∀ d, Dep.forMode .bit .zero = some d → d.Good (Cpu.bodyOf .bit .zero) := by dep_good
theorem Dep.good_and_zero : ∀ d, Dep.forMode .and .zero = some d → d.Good (Cpu.bodyOf .and .zero) := by dep_good
theorem Dep.good_rolMemory_zero : ∀ d, Dep.forMode .rolMemory .zero = some d → d.Good (Cpu.bodyOf .rolMemory .zero) := by dep_good
theorem Dep.good_plp_imp : ∀ d, Dep.forMode .plp .imp = some d → d.Good (Cpu.bodyOf .plp .imp) := by dep_good
theorem Dep.good_and_imm : ∀ d, Dep.forMode .and .imm = some d → d.Good (Cpu.bodyOf .and .imm) := by dep_good
theorem Dep.good_rolAcc_acc : ∀ d, Dep.forMode .rolAcc .acc = some d → d.Good (Cpu.bodyOf .rolAcc .acc) := by dep_good
theorem Dep.good_bit_abs : ∀ d, Dep.forMode .bit .abs = some d → d.Good (Cpu.bodyOf .bit .abs) := by dep_good
theorem Dep.good_and_abs : ∀ d, Dep.forMode .and .abs = some d → d.Good (Cpu.bodyOf .and .abs) := by dep_good
theorem Dep.good_rolMemory_abs : ∀ d, Dep.forMode .rolMemory .abs = some d → d.Good (Cpu.bodyOf .rolMemory .abs) := by dep_good
theorem Dep.good_bmi_rel : ∀ d, Dep.forMode .bmi .rel = some d → d.Good (Cpu.bodyOf .bmi .rel) := by dep_good
theorem Dep.good_and_indY : ∀ d, Dep.forMode .and .indY = some d → d.Good (Cpu.bodyOf .and .indY) := by dep_good
theorem Dep.good_and_zeroX : ∀ d, Dep.forMode .and .zeroX = some d → d.Good (Cpu.bodyOf .and .zeroX) := by dep_good
theorem Dep.good_rolMemory_zeroX : ∀ d, Dep.forMode .rolMemory .zeroX = some d → d.Good (Cpu.bodyOf .rolMemory .zeroX) := by dep_good
theorem Dep.good_sec_imp : ∀ d, Dep.forMode .sec .imp = some d → d.Good (Cpu.bodyOf .sec .imp) := by dep_good
theorem Dep.good_and_absY : ∀ d, Dep.forMode .and .absY = some d → d.Good (Cpu.bodyOf .and .absY) := by dep_good
theorem Dep.good_and_absX : ∀ d, Dep.forMode .and .absX = some d → d.Good (Cpu.bodyOf .and .absX) := by dep_good
theorem Dep.good_rolMemory_absXW : ∀ d, Dep.forMode .rolMemory .absXW = some d → d.Good (Cpu.bodyOf .rolMemory .absXW) := by dep_good
theorem Dep.good_rti_imp : ∀ d, Dep.forMode .rti .imp = some d → d.Good (Cpu.bodyOf .rti .imp) := by dep_good
theorem Dep.good_eor_indX : ∀ d, Dep.forMode .eor .indX = some d → d.Good (Cpu.bodyOf .eor .indX) := by dep_good
theorem Dep.good_eor_zero : ∀ d, Dep.forMode .eor .zero = some d → d.Good (Cpu.bodyOf .eor .zero) := by dep_good
theorem Dep.good_lsrMemory_zero : ∀ d, Dep.forMode .lsrMemory .zero = some d → d.Good (Cpu.bodyOf .lsrMemory .zero) := by dep_good
theorem Dep.good_pha_imp : ∀ d, Dep.forMode .pha .imp = some d → d.Good (Cpu.bodyOf .pha .imp) := by dep_good
theorem Dep.good_eor_imm : ∀ d, Dep.forMode .eor .imm = some d → d.Good (Cpu.bodyOf .eor .imm) := by dep_good
theorem Dep.good_lsrAcc_acc : ∀ d, Dep.forMode .lsrAcc .acc = some d → d.Good (Cpu.bodyOf .lsrAcc .acc) := by dep_good
theorem Dep.good_jmpAbs_abs : ∀ d, Dep.forMode .jmpAbs .abs = some d → d.Good (Cpu.bodyOf .jmpAbs .abs) := by dep_good
theorem Dep.good_eor_abs : ∀ d, Dep.forMode .eor .abs = some d → d.Good (Cpu.bodyOf .eor .abs) := by dep_good
theorem Dep.good_lsrMemory_abs : ∀ d, Dep.forMode .lsrMemory .abs = some d → d.Good (Cpu.bodyOf .lsrMemory .abs) := by dep_good
theorem Dep.good_bvc_rel : ∀ d, Dep.forMode .bvc .rel = some d → d.Good (Cpu.bodyOf .bvc .rel) := by dep_good
theorem Dep.good_eor_indY : ∀ d, Dep.forMode .eor .indY = some d → d.Good (Cpu.bodyOf .eor .indY) := by dep_good
theorem Dep.good_eor_zeroX : ∀ d, Dep.forMode .eor .zeroX = some d → d.Good (Cpu.bodyOf .eor .zeroX) := by dep_good
theorem Dep.good_lsrMemory_zeroX : ∀ d, Dep.forMode .lsrMemory .zeroX = some d → d.Good (Cpu.bodyOf .lsrMemory .zeroX) := by dep_good
theorem Dep.good_cli_imp : ∀ d, Dep.forMode .cli .imp = some d → d.Good (Cpu.bodyOf .cli .imp) := by dep_good
theorem Dep.good_eor_absY : ∀ d, Dep.forMode .eor .absY = some d → d.Good (Cpu.bodyOf .eor .absY) := by dep_good
theorem Dep.good_eor_absX : ∀ d, Dep.forMode .eor .absX = some d → d.Good (Cpu.bodyOf .eor .absX) := by dep_good
theorem Dep.good_lsrMemory_absXW : ∀ d, Dep.forMode .lsrMemory .absXW = some d → d.Good (Cpu.bodyOf .lsrMemory .absXW) := by dep_good
theorem Dep.good_rts_imp : ∀ d, Dep.forMode .rts .imp = some d → d.Good (Cpu.bodyOf .rts .imp) := by dep_good
theorem Dep.good_adc_indX : ∀ d, Dep.forMode .adc .indX = some d → d.Good (Cpu.bodyOf .adc .indX) := by dep_good
theorem Dep.good_adc_zero : ∀ d, Dep.forMode .adc .zero = some d → d.Good (Cpu.bodyOf .adc .zero) := by dep_good
theorem Dep.good_rorMemory_zero : ∀ d, Dep.forMode .rorMemory .zero = some d → d.Good (Cpu.bodyOf .rorMemory .zero) := by dep_good
theorem Dep.good_pla_imp : ∀ d, Dep.forMode .pla .imp = some d → d.Good (Cpu.bodyOf .pla .imp) := by dep_good
theorem Dep.good_adc_imm : ∀ d, Dep.forMode .adc .imm = some d → d.Good (Cpu.bodyOf .adc .imm) := by dep_good
theorem Dep.good_rorAcc_acc : ∀ d, Dep.forMode .rorAcc .acc = some d → d.Good (Cpu.bodyOf .rorAcc .acc) := by dep_good
theorem Dep.good_jmpInd_ind : ∀ d, Dep.forMode .jmpInd .ind = some d → d.Good (Cpu.bodyOf .jmpInd .ind) := by dep_good
theorem Dep.good_adc_abs : ∀ d, Dep.forMode .adc .abs = some d → d.Good (Cpu.bodyOf .adc .abs) := by dep_good
theorem Dep.good_rorMemory_abs : ∀ d, Dep.forMode .rorMemory .abs = some d → d.Good (Cpu.bodyOf .rorMemory .abs) := by dep_good
theorem Dep.good_bvs_rel : ∀ d, Dep.forMode .bvs .rel = some d → d.Good (Cpu.bodyOf .bvs .rel) := by dep_good
theorem Dep.good_adc_indY : ∀ d, Dep.forMode .adc .indY = some d → d.Good (Cpu.bodyOf .adc .indY) := by dep_good
theorem Dep.good_adc_zeroX : ∀ d, Dep.forMode .adc .zeroX = some d → d.Good (Cpu.bodyOf .adc .zeroX) := by dep_good
theorem Dep.good_rorMemory_zeroX : ∀ d, Dep.forMode .rorMemory .zeroX = some d → d.Good (Cpu.bodyOf .rorMemory .zeroX) := by dep_good
theorem Dep.good_sei_imp : ∀ d, Dep.forMode .sei .imp = some d → d.Good (Cpu.bodyOf .sei .imp) := by dep_good
theorem Dep.good_adc_absY : ∀ d, Dep.forMode .adc .absY = some d → d.Good (Cpu.bodyOf .adc .absY) := by dep_good
theorem Dep.good_adc_absX : ∀ d, Dep.forMode .adc .absX = some d → d.Good (Cpu.bodyOf .adc .absX) := by dep_good
theorem Dep.good_rorMemory_absXW : ∀ d, Dep.forMode .rorMemory .absXW = some d → d.Good (Cpu.bodyOf .rorMemory .absXW) := by dep_good
theorem Dep.good_nop_imm : ∀ d, Dep.forMode .nop .imm = some d → d.Good (Cpu.bodyOf .nop .imm) := by dep_good
theorem Dep.good_sta_indX : ∀ d, Dep.forMode .sta .indX = some d → d.Good (Cpu.bodyOf .sta .indX) := by dep_good
theorem Dep.good_sty_zero : ∀ d, Dep.forMode .sty .zero = some d → d.Good (Cpu.bodyOf .sty .zero) := by dep_good
theorem Dep.good_sta_zero : ∀ d, Dep.forMode .sta .zero = some d → d.Good (Cpu.bodyOf .sta .zero) := by dep_good
theorem Dep.good_stx_zero : ∀ d, Dep.forMode .stx .zero = some d → d.Good (Cpu.bodyOf .stx .zero) := by dep_good
theorem Dep.good_dey_imp : ∀ d, Dep.forMode .dey .imp = some d → d.Good (Cpu.bodyOf .dey .imp) := by dep_good
theorem Dep.good_txa_imp : ∀ d, Dep.forMode .txa .imp = some d → d.Good (Cpu.bodyOf .txa .imp) := by dep_good
theorem Dep.good_sty_abs : ∀ d, Dep.forMode .sty .abs = some d → d.Good (Cpu.bodyOf .sty .abs) := by dep_good
theorem Dep.good_sta_abs : ∀ d, Dep.forMode .sta .abs = some d → d.Good (Cpu.bodyOf .sta .abs) := by dep_good
theorem Dep.good_stx_abs : ∀ d, Dep.forMode .stx .abs = some d → d.Good (Cpu.bodyOf .stx .abs) := by dep_good
theorem Dep.good_bcc_rel : ∀ d, Dep.forMode .bcc .rel = some d → d.Good (Cpu.bodyOf .bcc .rel) := by dep_good
theorem Dep.good_sta_indYW : ∀ d, Dep.forMode .sta .indYW = some d → d.Good (Cpu.bodyOf .sta .indYW) := by dep_good
theorem Dep.good_sty_zeroX : ∀ d, Dep.forMode .sty .zeroX = some d → d.Good (Cpu.bodyOf .sty .zeroX) := by dep_good
theorem Dep.good_sta_zeroX : ∀ d, Dep.forMode .sta .zeroX = some d → d.Good (Cpu.bodyOf .sta .zeroX) := by dep_good
theorem Dep.good_stx_zeroY : ∀ d, Dep.forMode .stx .zeroY = some d → d.Good (Cpu.bodyOf .stx .zeroY) := by dep_good
theorem Dep.good_tya_imp : ∀ d, Dep.forMode .tya .imp = some d → d.Good (Cpu.bodyOf .tya .imp) := by dep_good
theorem Dep.good_sta_absYW : ∀ d, Dep.forMode .sta .absYW = some d → d.Good (Cpu.bodyOf .sta .absYW) := by dep_good
theorem Dep.good_txs_imp : ∀ d, Dep.forMode .txs .imp = some d → d.Good (Cpu.bodyOf .txs .imp) := by dep_good
theorem Dep.good_sta_absXW : ∀ d, Dep.forMode .sta .absXW = some d → d.Good (Cpu.bodyOf .sta .absXW) := by dep_good
theorem Dep.good_ldy_imm : ∀ d, Dep.forMode .ldy .imm = some d → d.Good (Cpu.bodyOf .ldy .imm) := by dep_good
theorem Dep.good_lda_indX : ∀ d, Dep.forMode .lda .indX = some d → d.Good (Cpu.bodyOf .lda .indX) := by dep_good
theorem Dep.good_ldx_imm : ∀ d, Dep.forMode .ldx .imm = some d → d.Good (Cpu.bodyOf .ldx .imm) := by dep_good
theorem Dep.good_ldy_zero : ∀ d, Dep.forMode .ldy .zero = some d → d.Good (Cpu.bodyOf .ldy .zero) := by dep_good
theorem Dep.good_lda_zero : ∀ d, Dep.forMode .lda .zero = some d → d.Good (Cpu.bodyOf .lda .zero) := by dep_good
theorem Dep.good_ldx_zero : ∀ d, Dep.forMode .ldx .zero = some d → d.Good (Cpu.bodyOf .ldx .zero) := by dep_good
theorem Dep.good_tay_imp : ∀ d, Dep.forMode .tay .imp = some d → d.Good (Cpu.bodyOf .tay .imp) := by dep_good
theorem Dep.good_lda_imm : ∀ d, Dep.forMode .lda .imm = some d → d.Good (Cpu.bodyOf .lda .imm) := by dep_good
theorem Dep.good_tax_imp : ∀ d, Dep.forMode .tax .imp = some d → d.Good (Cpu.bodyOf .tax .imp) := by dep_good
theorem Dep.good_ldy_abs : ∀ d, Dep.forMode .ldy .abs = some d → d.Good (Cpu.bodyOf .ldy .abs) := by dep_good
theorem Dep.good_lda_abs : ∀ d, Dep.forMode .lda .abs = some d → d.Good (Cpu.bodyOf .lda .abs) := by dep_good
theorem Dep.good_ldx_abs : ∀ d, Dep.forMode .ldx .abs = some d → d.Good (Cpu.bodyOf .ldx .abs) := by dep_good
theorem Dep.good_bcs_rel : ∀ d, Dep.forMode .bcs .rel = some d → d.Good (Cpu.bodyOf .bcs .rel) := by dep_good
theorem Dep.good_lda_indY : ∀ d, Dep.forMode .lda .indY = some d → d.Good (Cpu.bodyOf .lda .indY) := by dep_good
theorem Dep.good_ldy_zeroX : ∀ d, Dep.forMode .ldy .zeroX = some d → d.Good (Cpu.bodyOf .ldy .zeroX) := by dep_good
theorem Dep.good_lda_zeroX : ∀ d, Dep.forMode .lda .zeroX = some d → d.Good (Cpu.bodyOf .lda .zeroX) := by dep_good
theorem Dep.good_ldx_zeroY : ∀ d, Dep.forMode .ldx .zeroY = some d → d.Good (Cpu.bodyOf .ldx .zeroY) := by dep_good
theorem Dep.good_clv_imp : ∀ d, Dep.forMode .clv .imp = some d → d.Good (Cpu.bodyOf .clv .imp) := by dep_good
theorem Dep.good_lda_absY : ∀ d, Dep.forMode .lda .absY = some d → d.Good (Cpu.bodyOf .lda .absY) := by dep_good
theorem Dep.good_tsx_imp : ∀ d, Dep.forMode .tsx .imp = some d → d.Good (Cpu.bodyOf .tsx .imp) := by dep_good
theorem Dep.good_ldy_absX : ∀ d, Dep.forMode .ldy .absX = some d → d.Good (Cpu.bodyOf .ldy .absX) := by dep_good
theorem Dep.good_lda_absX : ∀ d, Dep.forMode .lda .absX = some d → d.Good (Cpu.bodyOf .lda .absX) := by dep_good
theorem Dep.good_ldx_absY : ∀ d, Dep.forMode .ldx .absY = some d → d.Good (Cpu.bodyOf .ldx .absY) := by dep_good
theorem Dep.good_cpy_imm : ∀ d, Dep.forMode .cpy .imm = some d → d.Good (Cpu.bodyOf .cpy .imm) := by dep_good
theorem Dep.good_cpa_indX : ∀ d, Dep.forMode .cpa .indX = some d → d.Good (Cpu.bodyOf .cpa .indX) := by dep_good
theorem Dep.good_cpy_zero : ∀ d, Dep.forMode .cpy .zero = some d → d.Good (Cpu.bodyOf .cpy .zero) := by dep_good
theorem Dep.good_cpa_zero : ∀ d, Dep.forMode .cpa .zero = some d → d.Good (Cpu.bodyOf .cpa .zero) := by dep_good
theorem Dep.good_dec_zero : ∀ d, Dep.forMode .dec .zero = some d → d.Good (Cpu.bodyOf .dec .zero) := by dep_good
theorem Dep.good_iny_imp : ∀ d, Dep.forMode .iny .imp = some d → d.Good (Cpu.bodyOf .iny .imp) := by dep_good
theorem Dep.good_cpa_imm : ∀ d, Dep.forMode .cpa .imm = some d → d.Good (Cpu.bodyOf .cpa .imm) := by dep_good
theorem Dep.good_dex_imp : ∀ d, Dep.forMode .dex .imp = some d → d.Good (Cpu.bodyOf .dex .imp) := by dep_good
theorem Dep.good_cpy_abs : ∀ d, Dep.forMode .cpy .abs = some d → d.Good (Cpu.bodyOf .cpy .abs) := by dep_good
theorem Dep.good_cpa_abs : ∀ d, Dep.forMode .cpa .abs = some d → d.Good (Cpu.bodyOf .cpa .abs) := by dep_good
theorem Dep.good_dec_abs : ∀ d, Dep.forMode .dec .abs = some d → d.Good (Cpu.bodyOf .dec .abs) := by dep_good
theorem Dep.good_bne_rel : ∀ d, Dep.forMode .bne .rel = some d → d.Good (Cpu.bodyOf .bne .rel) := by dep_good
theorem Dep.good_cpa_indY : ∀ d, Dep.forMode .cpa .indY = some d → d.Good (Cpu.bodyOf .cpa .indY) := by dep_good
theorem Dep.good_cpa_zeroX : ∀ d, Dep.forMode .cpa .zeroX = some d → d.Good (Cpu.bodyOf .cpa .zeroX) := by dep_good
theorem Dep.good_dec_zeroX : ∀ d, Dep.forMode .dec .zeroX = some d → d.Good (Cpu.bodyOf .dec .zeroX) := by dep_good
theorem Dep.good_cld_imp : ∀ d, Dep.forMode .cld .imp = some d → d.Good (Cpu.bodyOf .cld .imp) := by dep_good
theorem Dep.good_cpa_absY : ∀ d, Dep.forMode .cpa .absY = some d → d.Good (Cpu.bodyOf .cpa .absY) := by dep_good
theorem Dep.good_cpa_absX : ∀ d, Dep.forMode .cpa .absX = some d → d.Good (Cpu.bodyOf .cpa .absX) := by dep_good
theorem Dep.good_dec_absXW : ∀ d, Dep.forMode .dec .absXW = some d → d.Good (Cpu.bodyOf .dec .absXW) := by dep_good
theorem Dep.good_cpx_imm : ∀ d, Dep.forMode .cpx .imm = some d → d.Good (Cpu.bodyOf .cpx .imm) := by dep_good
theorem Dep.good_sbc_indX : ∀ d, Dep.forMode .sbc .indX = some d → d.Good (Cpu.bodyOf .sbc .indX) := by dep_good
theorem Dep.good_cpx_zero : ∀ d, Dep.forMode .cpx .zero = some d → d.Good (Cpu.bodyOf .cpx .zero) := by dep_good
theorem Dep.good_sbc_zero : ∀ d, Dep.forMode .sbc .zero = some d → d.Good (Cpu.bodyOf .sbc .zero) := by dep_good
theorem Dep.good_inc_zero : ∀ d, Dep.forMode .inc .zero = some d → d.Good (Cpu.bodyOf .inc .zero) := by dep_good
theorem Dep.good_inx_imp : ∀ d, Dep.forMode .inx .imp = some d → d.Good (Cpu.bodyOf .inx .imp) := by dep_good
theorem Dep.good_sbc_imm : ∀ d, Dep.forMode .sbc .imm = some d → d.Good (Cpu.bodyOf .sbc .imm) := by dep_good
theorem Dep.good_cpx_abs : ∀ d, Dep.forMode .cpx .abs = some d → d.Good (Cpu.bodyOf .cpx .abs) := by dep_good
theorem Dep.good_sbc_abs : ∀ d, Dep.forMode .sbc .abs = some d → d.Good (Cpu.bodyOf .sbc .abs) := by dep_good
theorem Dep.good_inc_abs : ∀ d, Dep.forMode .inc .abs = some d → d.Good (Cpu.bodyOf .inc .abs) := by dep_good
theorem Dep.good_beq_rel : ∀ d, Dep.forMode .beq .rel = some d → d.Good (Cpu.bodyOf .beq .rel) := by dep_good
theorem Dep.good_sbc_indY : ∀ d, Dep.forMode .sbc .indY = some d → d.Good (Cpu.bodyOf .sbc .indY) := by dep_good
theorem Dep.good_sbc_zeroX : ∀ d, Dep.forMode .sbc .zeroX = some d → d.Good (Cpu.bodyOf .sbc .zeroX) := by dep_good
theorem Dep.good_inc_zeroX : ∀ d, Dep.forMode .inc .zeroX = some d → d.Good (Cpu.bodyOf .inc .zeroX) := by dep_good
theorem Dep.good_sed_imp : ∀ d, Dep.forMode .sed .imp = some d → d.Good (Cpu.bodyOf .sed .imp) := by dep_good
theorem Dep.good_sbc_absY : ∀ d, Dep.forMode .sbc .absY = some d → d.Good (Cpu.bodyOf .sbc .absY) := by dep_good
theorem Dep.good_sbc_absX : ∀ d, Dep.forMode .sbc .absX = some d → d.Good (Cpu.bodyOf .sbc .absX) := by dep_good
theorem Dep.good_inc_absXW : ∀ d, Dep.forMode .inc .absXW = some d → d.Good (Cpu.bodyOf .inc .absXW) := by dep_good

/-- The table is right at opcode `n`. -/
def Dep.GoodAt (n : Nat) : Prop := ∀ d, depOf (UInt8.ofNat n) = some d → d.Good (Cpu.body (UInt8.ofNat n))

theorem Dep.at_0 : Dep.GoodAt 0 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 0).toNat]! = .brk := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 0).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_1 : Dep.GoodAt 1 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 1).toNat]! = .ora := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 1).toNat]! = .indX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_ora_indX d h
theorem Dep.at_2 : Dep.GoodAt 2 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 2).toNat]! = .hlt := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 2).toNat]! = .none := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_3 : Dep.GoodAt 3 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 3).toNat]! = .slo := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 3).toNat]! = .indX := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_4 : Dep.GoodAt 4 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 4).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 4).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_zero d h
theorem Dep.at_5 : Dep.GoodAt 5 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 5).toNat]! = .ora := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 5).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_ora_zero d h
theorem Dep.at_6 : Dep.GoodAt 6 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 6).toNat]! = .aslMemory := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 6).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_aslMemory_zero d h
theorem Dep.at_7 : Dep.GoodAt 7 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 7).toNat]! = .slo := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 7).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_8 : Dep.GoodAt 8 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 8).toNat]! = .php := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 8).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_php_imp d h
theorem Dep.at_9 : Dep.GoodAt 9 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 9).toNat]! = .ora := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 9).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_ora_imm d h
theorem Dep.at_10 : Dep.GoodAt 10 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 10).toNat]! = .aslAcc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 10).toNat]! = .acc := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_aslAcc_acc d h
theorem Dep.at_11 : Dep.GoodAt 11 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 11).toNat]! = .aac := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 11).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_12 : Dep.GoodAt 12 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 12).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 12).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_abs d h
theorem Dep.at_13 : Dep.GoodAt 13 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 13).toNat]! = .ora := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 13).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_ora_abs d h
theorem Dep.at_14 : Dep.GoodAt 14 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 14).toNat]! = .aslMemory := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 14).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_aslMemory_abs d h
theorem Dep.at_15 : Dep.GoodAt 15 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 15).toNat]! = .slo := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 15).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_16 : Dep.GoodAt 16 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 16).toNat]! = .bpl := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 16).toNat]! = .rel := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_bpl_rel d h
theorem Dep.at_17 : Dep.GoodAt 17 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 17).toNat]! = .ora := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 17).toNat]! = .indY := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_ora_indY d h
theorem Dep.at_18 : Dep.GoodAt 18 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 18).toNat]! = .hlt := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 18).toNat]! = .none := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_19 : Dep.GoodAt 19 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 19).toNat]! = .slo := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 19).toNat]! = .indYW := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_20 : Dep.GoodAt 20 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 20).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 20).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_zeroX d h
theorem Dep.at_21 : Dep.GoodAt 21 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 21).toNat]! = .ora := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 21).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_ora_zeroX d h
theorem Dep.at_22 : Dep.GoodAt 22 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 22).toNat]! = .aslMemory := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 22).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_aslMemory_zeroX d h
theorem Dep.at_23 : Dep.GoodAt 23 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 23).toNat]! = .slo := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 23).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_24 : Dep.GoodAt 24 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 24).toNat]! = .clc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 24).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_clc_imp d h
theorem Dep.at_25 : Dep.GoodAt 25 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 25).toNat]! = .ora := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 25).toNat]! = .absY := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_ora_absY d h
theorem Dep.at_26 : Dep.GoodAt 26 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 26).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 26).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_imp d h
theorem Dep.at_27 : Dep.GoodAt 27 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 27).toNat]! = .slo := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 27).toNat]! = .absYW := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_28 : Dep.GoodAt 28 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 28).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 28).toNat]! = .absX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_absX d h
theorem Dep.at_29 : Dep.GoodAt 29 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 29).toNat]! = .ora := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 29).toNat]! = .absX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_ora_absX d h
theorem Dep.at_30 : Dep.GoodAt 30 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 30).toNat]! = .aslMemory := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 30).toNat]! = .absXW := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_aslMemory_absXW d h
theorem Dep.at_31 : Dep.GoodAt 31 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 31).toNat]! = .slo := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 31).toNat]! = .absXW := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_32 : Dep.GoodAt 32 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 32).toNat]! = .jsr := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 32).toNat]! = .other := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_jsr_other d h
theorem Dep.at_33 : Dep.GoodAt 33 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 33).toNat]! = .and := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 33).toNat]! = .indX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_and_indX d h
theorem Dep.at_34 : Dep.GoodAt 34 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 34).toNat]! = .hlt := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 34).toNat]! = .none := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_35 : Dep.GoodAt 35 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 35).toNat]! = .rla := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 35).toNat]! = .indX := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_36 : Dep.GoodAt 36 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 36).toNat]! = .bit := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 36).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_bit_zero d h
theorem Dep.at_37 : Dep.GoodAt 37 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 37).toNat]! = .and := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 37).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_and_zero d h
theorem Dep.at_38 : Dep.GoodAt 38 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 38).toNat]! = .rolMemory := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 38).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_rolMemory_zero d h
theorem Dep.at_39 : Dep.GoodAt 39 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 39).toNat]! = .rla := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 39).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_40 : Dep.GoodAt 40 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 40).toNat]! = .plp := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 40).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_plp_imp d h
theorem Dep.at_41 : Dep.GoodAt 41 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 41).toNat]! = .and := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 41).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_and_imm d h
theorem Dep.at_42 : Dep.GoodAt 42 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 42).toNat]! = .rolAcc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 42).toNat]! = .acc := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_rolAcc_acc d h
theorem Dep.at_43 : Dep.GoodAt 43 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 43).toNat]! = .aac := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 43).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_44 : Dep.GoodAt 44 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 44).toNat]! = .bit := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 44).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_bit_abs d h
theorem Dep.at_45 : Dep.GoodAt 45 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 45).toNat]! = .and := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 45).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_and_abs d h
theorem Dep.at_46 : Dep.GoodAt 46 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 46).toNat]! = .rolMemory := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 46).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_rolMemory_abs d h
theorem Dep.at_47 : Dep.GoodAt 47 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 47).toNat]! = .rla := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 47).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_48 : Dep.GoodAt 48 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 48).toNat]! = .bmi := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 48).toNat]! = .rel := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_bmi_rel d h
theorem Dep.at_49 : Dep.GoodAt 49 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 49).toNat]! = .and := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 49).toNat]! = .indY := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_and_indY d h
theorem Dep.at_50 : Dep.GoodAt 50 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 50).toNat]! = .hlt := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 50).toNat]! = .none := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_51 : Dep.GoodAt 51 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 51).toNat]! = .rla := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 51).toNat]! = .indYW := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_52 : Dep.GoodAt 52 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 52).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 52).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_zeroX d h
theorem Dep.at_53 : Dep.GoodAt 53 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 53).toNat]! = .and := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 53).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_and_zeroX d h
theorem Dep.at_54 : Dep.GoodAt 54 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 54).toNat]! = .rolMemory := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 54).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_rolMemory_zeroX d h
theorem Dep.at_55 : Dep.GoodAt 55 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 55).toNat]! = .rla := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 55).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_56 : Dep.GoodAt 56 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 56).toNat]! = .sec := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 56).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_sec_imp d h
theorem Dep.at_57 : Dep.GoodAt 57 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 57).toNat]! = .and := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 57).toNat]! = .absY := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_and_absY d h
theorem Dep.at_58 : Dep.GoodAt 58 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 58).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 58).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_imp d h
theorem Dep.at_59 : Dep.GoodAt 59 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 59).toNat]! = .rla := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 59).toNat]! = .absYW := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_60 : Dep.GoodAt 60 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 60).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 60).toNat]! = .absX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_absX d h
theorem Dep.at_61 : Dep.GoodAt 61 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 61).toNat]! = .and := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 61).toNat]! = .absX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_and_absX d h
theorem Dep.at_62 : Dep.GoodAt 62 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 62).toNat]! = .rolMemory := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 62).toNat]! = .absXW := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_rolMemory_absXW d h
theorem Dep.at_63 : Dep.GoodAt 63 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 63).toNat]! = .rla := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 63).toNat]! = .absXW := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_64 : Dep.GoodAt 64 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 64).toNat]! = .rti := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 64).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_rti_imp d h
theorem Dep.at_65 : Dep.GoodAt 65 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 65).toNat]! = .eor := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 65).toNat]! = .indX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_eor_indX d h
theorem Dep.at_66 : Dep.GoodAt 66 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 66).toNat]! = .hlt := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 66).toNat]! = .none := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_67 : Dep.GoodAt 67 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 67).toNat]! = .sre := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 67).toNat]! = .indX := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_68 : Dep.GoodAt 68 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 68).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 68).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_zero d h
theorem Dep.at_69 : Dep.GoodAt 69 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 69).toNat]! = .eor := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 69).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_eor_zero d h
theorem Dep.at_70 : Dep.GoodAt 70 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 70).toNat]! = .lsrMemory := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 70).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_lsrMemory_zero d h
theorem Dep.at_71 : Dep.GoodAt 71 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 71).toNat]! = .sre := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 71).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_72 : Dep.GoodAt 72 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 72).toNat]! = .pha := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 72).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_pha_imp d h
theorem Dep.at_73 : Dep.GoodAt 73 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 73).toNat]! = .eor := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 73).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_eor_imm d h
theorem Dep.at_74 : Dep.GoodAt 74 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 74).toNat]! = .lsrAcc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 74).toNat]! = .acc := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_lsrAcc_acc d h
theorem Dep.at_75 : Dep.GoodAt 75 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 75).toNat]! = .asr := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 75).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_76 : Dep.GoodAt 76 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 76).toNat]! = .jmpAbs := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 76).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_jmpAbs_abs d h
theorem Dep.at_77 : Dep.GoodAt 77 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 77).toNat]! = .eor := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 77).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_eor_abs d h
theorem Dep.at_78 : Dep.GoodAt 78 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 78).toNat]! = .lsrMemory := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 78).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_lsrMemory_abs d h
theorem Dep.at_79 : Dep.GoodAt 79 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 79).toNat]! = .sre := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 79).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_80 : Dep.GoodAt 80 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 80).toNat]! = .bvc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 80).toNat]! = .rel := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_bvc_rel d h
theorem Dep.at_81 : Dep.GoodAt 81 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 81).toNat]! = .eor := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 81).toNat]! = .indY := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_eor_indY d h
theorem Dep.at_82 : Dep.GoodAt 82 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 82).toNat]! = .hlt := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 82).toNat]! = .none := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_83 : Dep.GoodAt 83 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 83).toNat]! = .sre := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 83).toNat]! = .indYW := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_84 : Dep.GoodAt 84 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 84).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 84).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_zeroX d h
theorem Dep.at_85 : Dep.GoodAt 85 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 85).toNat]! = .eor := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 85).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_eor_zeroX d h
theorem Dep.at_86 : Dep.GoodAt 86 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 86).toNat]! = .lsrMemory := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 86).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_lsrMemory_zeroX d h
theorem Dep.at_87 : Dep.GoodAt 87 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 87).toNat]! = .sre := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 87).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_88 : Dep.GoodAt 88 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 88).toNat]! = .cli := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 88).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_cli_imp d h
theorem Dep.at_89 : Dep.GoodAt 89 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 89).toNat]! = .eor := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 89).toNat]! = .absY := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_eor_absY d h
theorem Dep.at_90 : Dep.GoodAt 90 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 90).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 90).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_imp d h
theorem Dep.at_91 : Dep.GoodAt 91 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 91).toNat]! = .sre := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 91).toNat]! = .absYW := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_92 : Dep.GoodAt 92 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 92).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 92).toNat]! = .absX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_absX d h
theorem Dep.at_93 : Dep.GoodAt 93 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 93).toNat]! = .eor := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 93).toNat]! = .absX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_eor_absX d h
theorem Dep.at_94 : Dep.GoodAt 94 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 94).toNat]! = .lsrMemory := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 94).toNat]! = .absXW := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_lsrMemory_absXW d h
theorem Dep.at_95 : Dep.GoodAt 95 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 95).toNat]! = .sre := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 95).toNat]! = .absXW := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_96 : Dep.GoodAt 96 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 96).toNat]! = .rts := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 96).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_rts_imp d h
theorem Dep.at_97 : Dep.GoodAt 97 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 97).toNat]! = .adc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 97).toNat]! = .indX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_adc_indX d h
theorem Dep.at_98 : Dep.GoodAt 98 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 98).toNat]! = .hlt := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 98).toNat]! = .none := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_99 : Dep.GoodAt 99 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 99).toNat]! = .rra := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 99).toNat]! = .indX := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_100 : Dep.GoodAt 100 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 100).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 100).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_zero d h
theorem Dep.at_101 : Dep.GoodAt 101 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 101).toNat]! = .adc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 101).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_adc_zero d h
theorem Dep.at_102 : Dep.GoodAt 102 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 102).toNat]! = .rorMemory := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 102).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_rorMemory_zero d h
theorem Dep.at_103 : Dep.GoodAt 103 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 103).toNat]! = .rra := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 103).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_104 : Dep.GoodAt 104 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 104).toNat]! = .pla := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 104).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_pla_imp d h
theorem Dep.at_105 : Dep.GoodAt 105 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 105).toNat]! = .adc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 105).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_adc_imm d h
theorem Dep.at_106 : Dep.GoodAt 106 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 106).toNat]! = .rorAcc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 106).toNat]! = .acc := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_rorAcc_acc d h
theorem Dep.at_107 : Dep.GoodAt 107 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 107).toNat]! = .arr := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 107).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_108 : Dep.GoodAt 108 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 108).toNat]! = .jmpInd := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 108).toNat]! = .ind := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_jmpInd_ind d h
theorem Dep.at_109 : Dep.GoodAt 109 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 109).toNat]! = .adc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 109).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_adc_abs d h
theorem Dep.at_110 : Dep.GoodAt 110 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 110).toNat]! = .rorMemory := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 110).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_rorMemory_abs d h
theorem Dep.at_111 : Dep.GoodAt 111 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 111).toNat]! = .rra := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 111).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_112 : Dep.GoodAt 112 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 112).toNat]! = .bvs := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 112).toNat]! = .rel := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_bvs_rel d h
theorem Dep.at_113 : Dep.GoodAt 113 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 113).toNat]! = .adc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 113).toNat]! = .indY := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_adc_indY d h
theorem Dep.at_114 : Dep.GoodAt 114 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 114).toNat]! = .hlt := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 114).toNat]! = .none := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_115 : Dep.GoodAt 115 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 115).toNat]! = .rra := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 115).toNat]! = .indYW := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_116 : Dep.GoodAt 116 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 116).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 116).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_zeroX d h
theorem Dep.at_117 : Dep.GoodAt 117 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 117).toNat]! = .adc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 117).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_adc_zeroX d h
theorem Dep.at_118 : Dep.GoodAt 118 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 118).toNat]! = .rorMemory := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 118).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_rorMemory_zeroX d h
theorem Dep.at_119 : Dep.GoodAt 119 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 119).toNat]! = .rra := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 119).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_120 : Dep.GoodAt 120 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 120).toNat]! = .sei := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 120).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_sei_imp d h
theorem Dep.at_121 : Dep.GoodAt 121 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 121).toNat]! = .adc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 121).toNat]! = .absY := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_adc_absY d h
theorem Dep.at_122 : Dep.GoodAt 122 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 122).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 122).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_imp d h
theorem Dep.at_123 : Dep.GoodAt 123 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 123).toNat]! = .rra := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 123).toNat]! = .absYW := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_124 : Dep.GoodAt 124 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 124).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 124).toNat]! = .absX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_absX d h
theorem Dep.at_125 : Dep.GoodAt 125 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 125).toNat]! = .adc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 125).toNat]! = .absX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_adc_absX d h
theorem Dep.at_126 : Dep.GoodAt 126 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 126).toNat]! = .rorMemory := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 126).toNat]! = .absXW := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_rorMemory_absXW d h
theorem Dep.at_127 : Dep.GoodAt 127 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 127).toNat]! = .rra := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 127).toNat]! = .absXW := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_128 : Dep.GoodAt 128 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 128).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 128).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_imm d h
theorem Dep.at_129 : Dep.GoodAt 129 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 129).toNat]! = .sta := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 129).toNat]! = .indX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_sta_indX d h
theorem Dep.at_130 : Dep.GoodAt 130 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 130).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 130).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_imm d h
theorem Dep.at_131 : Dep.GoodAt 131 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 131).toNat]! = .sax := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 131).toNat]! = .indX := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_132 : Dep.GoodAt 132 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 132).toNat]! = .sty := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 132).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_sty_zero d h
theorem Dep.at_133 : Dep.GoodAt 133 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 133).toNat]! = .sta := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 133).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_sta_zero d h
theorem Dep.at_134 : Dep.GoodAt 134 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 134).toNat]! = .stx := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 134).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_stx_zero d h
theorem Dep.at_135 : Dep.GoodAt 135 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 135).toNat]! = .sax := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 135).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_136 : Dep.GoodAt 136 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 136).toNat]! = .dey := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 136).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_dey_imp d h
theorem Dep.at_137 : Dep.GoodAt 137 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 137).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 137).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_imm d h
theorem Dep.at_138 : Dep.GoodAt 138 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 138).toNat]! = .txa := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 138).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_txa_imp d h
theorem Dep.at_139 : Dep.GoodAt 139 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 139).toNat]! = .ane := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 139).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_140 : Dep.GoodAt 140 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 140).toNat]! = .sty := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 140).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_sty_abs d h
theorem Dep.at_141 : Dep.GoodAt 141 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 141).toNat]! = .sta := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 141).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_sta_abs d h
theorem Dep.at_142 : Dep.GoodAt 142 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 142).toNat]! = .stx := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 142).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_stx_abs d h
theorem Dep.at_143 : Dep.GoodAt 143 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 143).toNat]! = .sax := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 143).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_144 : Dep.GoodAt 144 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 144).toNat]! = .bcc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 144).toNat]! = .rel := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_bcc_rel d h
theorem Dep.at_145 : Dep.GoodAt 145 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 145).toNat]! = .sta := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 145).toNat]! = .indYW := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_sta_indYW d h
theorem Dep.at_146 : Dep.GoodAt 146 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 146).toNat]! = .hlt := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 146).toNat]! = .none := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_147 : Dep.GoodAt 147 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 147).toNat]! = .shaz := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 147).toNat]! = .other := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_148 : Dep.GoodAt 148 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 148).toNat]! = .sty := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 148).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_sty_zeroX d h
theorem Dep.at_149 : Dep.GoodAt 149 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 149).toNat]! = .sta := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 149).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_sta_zeroX d h
theorem Dep.at_150 : Dep.GoodAt 150 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 150).toNat]! = .stx := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 150).toNat]! = .zeroY := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_stx_zeroY d h
theorem Dep.at_151 : Dep.GoodAt 151 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 151).toNat]! = .sax := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 151).toNat]! = .zeroY := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_152 : Dep.GoodAt 152 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 152).toNat]! = .tya := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 152).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_tya_imp d h
theorem Dep.at_153 : Dep.GoodAt 153 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 153).toNat]! = .sta := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 153).toNat]! = .absYW := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_sta_absYW d h
theorem Dep.at_154 : Dep.GoodAt 154 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 154).toNat]! = .txs := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 154).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_txs_imp d h
theorem Dep.at_155 : Dep.GoodAt 155 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 155).toNat]! = .tas := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 155).toNat]! = .other := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_156 : Dep.GoodAt 156 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 156).toNat]! = .shy := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 156).toNat]! = .other := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_157 : Dep.GoodAt 157 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 157).toNat]! = .sta := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 157).toNat]! = .absXW := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_sta_absXW d h
theorem Dep.at_158 : Dep.GoodAt 158 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 158).toNat]! = .shx := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 158).toNat]! = .other := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_159 : Dep.GoodAt 159 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 159).toNat]! = .shaa := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 159).toNat]! = .other := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_160 : Dep.GoodAt 160 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 160).toNat]! = .ldy := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 160).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_ldy_imm d h
theorem Dep.at_161 : Dep.GoodAt 161 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 161).toNat]! = .lda := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 161).toNat]! = .indX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_lda_indX d h
theorem Dep.at_162 : Dep.GoodAt 162 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 162).toNat]! = .ldx := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 162).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_ldx_imm d h
theorem Dep.at_163 : Dep.GoodAt 163 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 163).toNat]! = .lax := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 163).toNat]! = .indX := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_164 : Dep.GoodAt 164 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 164).toNat]! = .ldy := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 164).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_ldy_zero d h
theorem Dep.at_165 : Dep.GoodAt 165 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 165).toNat]! = .lda := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 165).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_lda_zero d h
theorem Dep.at_166 : Dep.GoodAt 166 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 166).toNat]! = .ldx := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 166).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_ldx_zero d h
theorem Dep.at_167 : Dep.GoodAt 167 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 167).toNat]! = .lax := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 167).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_168 : Dep.GoodAt 168 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 168).toNat]! = .tay := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 168).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_tay_imp d h
theorem Dep.at_169 : Dep.GoodAt 169 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 169).toNat]! = .lda := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 169).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_lda_imm d h
theorem Dep.at_170 : Dep.GoodAt 170 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 170).toNat]! = .tax := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 170).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_tax_imp d h
theorem Dep.at_171 : Dep.GoodAt 171 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 171).toNat]! = .atx := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 171).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_172 : Dep.GoodAt 172 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 172).toNat]! = .ldy := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 172).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_ldy_abs d h
theorem Dep.at_173 : Dep.GoodAt 173 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 173).toNat]! = .lda := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 173).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_lda_abs d h
theorem Dep.at_174 : Dep.GoodAt 174 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 174).toNat]! = .ldx := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 174).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_ldx_abs d h
theorem Dep.at_175 : Dep.GoodAt 175 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 175).toNat]! = .lax := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 175).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_176 : Dep.GoodAt 176 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 176).toNat]! = .bcs := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 176).toNat]! = .rel := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_bcs_rel d h
theorem Dep.at_177 : Dep.GoodAt 177 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 177).toNat]! = .lda := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 177).toNat]! = .indY := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_lda_indY d h
theorem Dep.at_178 : Dep.GoodAt 178 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 178).toNat]! = .hlt := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 178).toNat]! = .none := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_179 : Dep.GoodAt 179 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 179).toNat]! = .lax := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 179).toNat]! = .indY := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_180 : Dep.GoodAt 180 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 180).toNat]! = .ldy := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 180).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_ldy_zeroX d h
theorem Dep.at_181 : Dep.GoodAt 181 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 181).toNat]! = .lda := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 181).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_lda_zeroX d h
theorem Dep.at_182 : Dep.GoodAt 182 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 182).toNat]! = .ldx := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 182).toNat]! = .zeroY := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_ldx_zeroY d h
theorem Dep.at_183 : Dep.GoodAt 183 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 183).toNat]! = .lax := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 183).toNat]! = .zeroY := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_184 : Dep.GoodAt 184 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 184).toNat]! = .clv := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 184).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_clv_imp d h
theorem Dep.at_185 : Dep.GoodAt 185 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 185).toNat]! = .lda := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 185).toNat]! = .absY := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_lda_absY d h
theorem Dep.at_186 : Dep.GoodAt 186 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 186).toNat]! = .tsx := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 186).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_tsx_imp d h
theorem Dep.at_187 : Dep.GoodAt 187 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 187).toNat]! = .las := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 187).toNat]! = .absY := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_188 : Dep.GoodAt 188 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 188).toNat]! = .ldy := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 188).toNat]! = .absX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_ldy_absX d h
theorem Dep.at_189 : Dep.GoodAt 189 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 189).toNat]! = .lda := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 189).toNat]! = .absX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_lda_absX d h
theorem Dep.at_190 : Dep.GoodAt 190 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 190).toNat]! = .ldx := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 190).toNat]! = .absY := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_ldx_absY d h
theorem Dep.at_191 : Dep.GoodAt 191 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 191).toNat]! = .lax := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 191).toNat]! = .absY := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_192 : Dep.GoodAt 192 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 192).toNat]! = .cpy := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 192).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_cpy_imm d h
theorem Dep.at_193 : Dep.GoodAt 193 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 193).toNat]! = .cpa := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 193).toNat]! = .indX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_cpa_indX d h
theorem Dep.at_194 : Dep.GoodAt 194 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 194).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 194).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_imm d h
theorem Dep.at_195 : Dep.GoodAt 195 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 195).toNat]! = .dcp := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 195).toNat]! = .indX := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_196 : Dep.GoodAt 196 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 196).toNat]! = .cpy := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 196).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_cpy_zero d h
theorem Dep.at_197 : Dep.GoodAt 197 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 197).toNat]! = .cpa := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 197).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_cpa_zero d h
theorem Dep.at_198 : Dep.GoodAt 198 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 198).toNat]! = .dec := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 198).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_dec_zero d h
theorem Dep.at_199 : Dep.GoodAt 199 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 199).toNat]! = .dcp := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 199).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_200 : Dep.GoodAt 200 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 200).toNat]! = .iny := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 200).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_iny_imp d h
theorem Dep.at_201 : Dep.GoodAt 201 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 201).toNat]! = .cpa := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 201).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_cpa_imm d h
theorem Dep.at_202 : Dep.GoodAt 202 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 202).toNat]! = .dex := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 202).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_dex_imp d h
theorem Dep.at_203 : Dep.GoodAt 203 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 203).toNat]! = .axs := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 203).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_204 : Dep.GoodAt 204 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 204).toNat]! = .cpy := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 204).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_cpy_abs d h
theorem Dep.at_205 : Dep.GoodAt 205 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 205).toNat]! = .cpa := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 205).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_cpa_abs d h
theorem Dep.at_206 : Dep.GoodAt 206 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 206).toNat]! = .dec := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 206).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_dec_abs d h
theorem Dep.at_207 : Dep.GoodAt 207 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 207).toNat]! = .dcp := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 207).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_208 : Dep.GoodAt 208 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 208).toNat]! = .bne := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 208).toNat]! = .rel := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_bne_rel d h
theorem Dep.at_209 : Dep.GoodAt 209 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 209).toNat]! = .cpa := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 209).toNat]! = .indY := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_cpa_indY d h
theorem Dep.at_210 : Dep.GoodAt 210 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 210).toNat]! = .hlt := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 210).toNat]! = .none := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_211 : Dep.GoodAt 211 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 211).toNat]! = .dcp := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 211).toNat]! = .indYW := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_212 : Dep.GoodAt 212 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 212).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 212).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_zeroX d h
theorem Dep.at_213 : Dep.GoodAt 213 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 213).toNat]! = .cpa := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 213).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_cpa_zeroX d h
theorem Dep.at_214 : Dep.GoodAt 214 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 214).toNat]! = .dec := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 214).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_dec_zeroX d h
theorem Dep.at_215 : Dep.GoodAt 215 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 215).toNat]! = .dcp := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 215).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_216 : Dep.GoodAt 216 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 216).toNat]! = .cld := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 216).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_cld_imp d h
theorem Dep.at_217 : Dep.GoodAt 217 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 217).toNat]! = .cpa := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 217).toNat]! = .absY := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_cpa_absY d h
theorem Dep.at_218 : Dep.GoodAt 218 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 218).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 218).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_imp d h
theorem Dep.at_219 : Dep.GoodAt 219 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 219).toNat]! = .dcp := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 219).toNat]! = .absYW := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_220 : Dep.GoodAt 220 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 220).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 220).toNat]! = .absX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_absX d h
theorem Dep.at_221 : Dep.GoodAt 221 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 221).toNat]! = .cpa := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 221).toNat]! = .absX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_cpa_absX d h
theorem Dep.at_222 : Dep.GoodAt 222 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 222).toNat]! = .dec := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 222).toNat]! = .absXW := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_dec_absXW d h
theorem Dep.at_223 : Dep.GoodAt 223 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 223).toNat]! = .dcp := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 223).toNat]! = .absXW := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_224 : Dep.GoodAt 224 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 224).toNat]! = .cpx := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 224).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_cpx_imm d h
theorem Dep.at_225 : Dep.GoodAt 225 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 225).toNat]! = .sbc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 225).toNat]! = .indX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_sbc_indX d h
theorem Dep.at_226 : Dep.GoodAt 226 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 226).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 226).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_imm d h
theorem Dep.at_227 : Dep.GoodAt 227 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 227).toNat]! = .isb := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 227).toNat]! = .indX := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_228 : Dep.GoodAt 228 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 228).toNat]! = .cpx := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 228).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_cpx_zero d h
theorem Dep.at_229 : Dep.GoodAt 229 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 229).toNat]! = .sbc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 229).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_sbc_zero d h
theorem Dep.at_230 : Dep.GoodAt 230 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 230).toNat]! = .inc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 230).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_inc_zero d h
theorem Dep.at_231 : Dep.GoodAt 231 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 231).toNat]! = .isb := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 231).toNat]! = .zero := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_232 : Dep.GoodAt 232 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 232).toNat]! = .inx := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 232).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_inx_imp d h
theorem Dep.at_233 : Dep.GoodAt 233 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 233).toNat]! = .sbc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 233).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_sbc_imm d h
theorem Dep.at_234 : Dep.GoodAt 234 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 234).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 234).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_imp d h
theorem Dep.at_235 : Dep.GoodAt 235 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 235).toNat]! = .sbc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 235).toNat]! = .imm := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_sbc_imm d h
theorem Dep.at_236 : Dep.GoodAt 236 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 236).toNat]! = .cpx := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 236).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_cpx_abs d h
theorem Dep.at_237 : Dep.GoodAt 237 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 237).toNat]! = .sbc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 237).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_sbc_abs d h
theorem Dep.at_238 : Dep.GoodAt 238 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 238).toNat]! = .inc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 238).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_inc_abs d h
theorem Dep.at_239 : Dep.GoodAt 239 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 239).toNat]! = .isb := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 239).toNat]! = .abs := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_240 : Dep.GoodAt 240 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 240).toNat]! = .beq := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 240).toNat]! = .rel := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_beq_rel d h
theorem Dep.at_241 : Dep.GoodAt 241 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 241).toNat]! = .sbc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 241).toNat]! = .indY := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_sbc_indY d h
theorem Dep.at_242 : Dep.GoodAt 242 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 242).toNat]! = .hlt := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 242).toNat]! = .none := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_243 : Dep.GoodAt 243 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 243).toNat]! = .isb := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 243).toNat]! = .indYW := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_244 : Dep.GoodAt 244 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 244).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 244).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_zeroX d h
theorem Dep.at_245 : Dep.GoodAt 245 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 245).toNat]! = .sbc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 245).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_sbc_zeroX d h
theorem Dep.at_246 : Dep.GoodAt 246 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 246).toNat]! = .inc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 246).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_inc_zeroX d h
theorem Dep.at_247 : Dep.GoodAt 247 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 247).toNat]! = .isb := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 247).toNat]! = .zeroX := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_248 : Dep.GoodAt 248 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 248).toNat]! = .sed := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 248).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_sed_imp d h
theorem Dep.at_249 : Dep.GoodAt 249 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 249).toNat]! = .sbc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 249).toNat]! = .absY := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_sbc_absY d h
theorem Dep.at_250 : Dep.GoodAt 250 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 250).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 250).toNat]! = .imp := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_imp d h
theorem Dep.at_251 : Dep.GoodAt 251 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 251).toNat]! = .isb := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 251).toNat]! = .absYW := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h
theorem Dep.at_252 : Dep.GoodAt 252 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 252).toNat]! = .nop := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 252).toNat]! = .absX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_nop_absX d h
theorem Dep.at_253 : Dep.GoodAt 253 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 253).toNat]! = .sbc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 253).toNat]! = .absX := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_sbc_absX d h
theorem Dep.at_254 : Dep.GoodAt 254 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 254).toNat]! = .inc := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 254).toNat]! = .absXW := by decide +kernel
  rw [depOf, ho, hm] at h
  rw [Cpu.body, ho, hm]
  exact Dep.good_inc_absXW d h
theorem Dep.at_255 : Dep.GoodAt 255 := by
  intro d h
  have ho : opTable[(UInt8.ofNat 255).toNat]! = .isb := by decide +kernel
  have hm : addrModeTable[(UInt8.ofNat 255).toNat]! = .absXW := by decide +kernel
  rw [depOf, ho, hm] at h
  exact nomatch h

theorem Dep.row_0 (n : Nat) (h1 : 0 ≤ n) (h2 : n < 16) : Dep.GoodAt n := by
  have e : n = 0 + (n - 0) := by omega
  have h3 : n - 0 < 16 := by omega
  rw [e]
  generalize n - 0 = m at h3
  match m, h3 with
  | 0, _ => exact Dep.at_0
  | 1, _ => exact Dep.at_1
  | 2, _ => exact Dep.at_2
  | 3, _ => exact Dep.at_3
  | 4, _ => exact Dep.at_4
  | 5, _ => exact Dep.at_5
  | 6, _ => exact Dep.at_6
  | 7, _ => exact Dep.at_7
  | 8, _ => exact Dep.at_8
  | 9, _ => exact Dep.at_9
  | 10, _ => exact Dep.at_10
  | 11, _ => exact Dep.at_11
  | 12, _ => exact Dep.at_12
  | 13, _ => exact Dep.at_13
  | 14, _ => exact Dep.at_14
  | 15, _ => exact Dep.at_15
  | m + 16, h => exact absurd h (by omega)
theorem Dep.row_1 (n : Nat) (h1 : 16 ≤ n) (h2 : n < 32) : Dep.GoodAt n := by
  have e : n = 16 + (n - 16) := by omega
  have h3 : n - 16 < 16 := by omega
  rw [e]
  generalize n - 16 = m at h3
  match m, h3 with
  | 0, _ => exact Dep.at_16
  | 1, _ => exact Dep.at_17
  | 2, _ => exact Dep.at_18
  | 3, _ => exact Dep.at_19
  | 4, _ => exact Dep.at_20
  | 5, _ => exact Dep.at_21
  | 6, _ => exact Dep.at_22
  | 7, _ => exact Dep.at_23
  | 8, _ => exact Dep.at_24
  | 9, _ => exact Dep.at_25
  | 10, _ => exact Dep.at_26
  | 11, _ => exact Dep.at_27
  | 12, _ => exact Dep.at_28
  | 13, _ => exact Dep.at_29
  | 14, _ => exact Dep.at_30
  | 15, _ => exact Dep.at_31
  | m + 16, h => exact absurd h (by omega)
theorem Dep.row_2 (n : Nat) (h1 : 32 ≤ n) (h2 : n < 48) : Dep.GoodAt n := by
  have e : n = 32 + (n - 32) := by omega
  have h3 : n - 32 < 16 := by omega
  rw [e]
  generalize n - 32 = m at h3
  match m, h3 with
  | 0, _ => exact Dep.at_32
  | 1, _ => exact Dep.at_33
  | 2, _ => exact Dep.at_34
  | 3, _ => exact Dep.at_35
  | 4, _ => exact Dep.at_36
  | 5, _ => exact Dep.at_37
  | 6, _ => exact Dep.at_38
  | 7, _ => exact Dep.at_39
  | 8, _ => exact Dep.at_40
  | 9, _ => exact Dep.at_41
  | 10, _ => exact Dep.at_42
  | 11, _ => exact Dep.at_43
  | 12, _ => exact Dep.at_44
  | 13, _ => exact Dep.at_45
  | 14, _ => exact Dep.at_46
  | 15, _ => exact Dep.at_47
  | m + 16, h => exact absurd h (by omega)
theorem Dep.row_3 (n : Nat) (h1 : 48 ≤ n) (h2 : n < 64) : Dep.GoodAt n := by
  have e : n = 48 + (n - 48) := by omega
  have h3 : n - 48 < 16 := by omega
  rw [e]
  generalize n - 48 = m at h3
  match m, h3 with
  | 0, _ => exact Dep.at_48
  | 1, _ => exact Dep.at_49
  | 2, _ => exact Dep.at_50
  | 3, _ => exact Dep.at_51
  | 4, _ => exact Dep.at_52
  | 5, _ => exact Dep.at_53
  | 6, _ => exact Dep.at_54
  | 7, _ => exact Dep.at_55
  | 8, _ => exact Dep.at_56
  | 9, _ => exact Dep.at_57
  | 10, _ => exact Dep.at_58
  | 11, _ => exact Dep.at_59
  | 12, _ => exact Dep.at_60
  | 13, _ => exact Dep.at_61
  | 14, _ => exact Dep.at_62
  | 15, _ => exact Dep.at_63
  | m + 16, h => exact absurd h (by omega)
theorem Dep.row_4 (n : Nat) (h1 : 64 ≤ n) (h2 : n < 80) : Dep.GoodAt n := by
  have e : n = 64 + (n - 64) := by omega
  have h3 : n - 64 < 16 := by omega
  rw [e]
  generalize n - 64 = m at h3
  match m, h3 with
  | 0, _ => exact Dep.at_64
  | 1, _ => exact Dep.at_65
  | 2, _ => exact Dep.at_66
  | 3, _ => exact Dep.at_67
  | 4, _ => exact Dep.at_68
  | 5, _ => exact Dep.at_69
  | 6, _ => exact Dep.at_70
  | 7, _ => exact Dep.at_71
  | 8, _ => exact Dep.at_72
  | 9, _ => exact Dep.at_73
  | 10, _ => exact Dep.at_74
  | 11, _ => exact Dep.at_75
  | 12, _ => exact Dep.at_76
  | 13, _ => exact Dep.at_77
  | 14, _ => exact Dep.at_78
  | 15, _ => exact Dep.at_79
  | m + 16, h => exact absurd h (by omega)
theorem Dep.row_5 (n : Nat) (h1 : 80 ≤ n) (h2 : n < 96) : Dep.GoodAt n := by
  have e : n = 80 + (n - 80) := by omega
  have h3 : n - 80 < 16 := by omega
  rw [e]
  generalize n - 80 = m at h3
  match m, h3 with
  | 0, _ => exact Dep.at_80
  | 1, _ => exact Dep.at_81
  | 2, _ => exact Dep.at_82
  | 3, _ => exact Dep.at_83
  | 4, _ => exact Dep.at_84
  | 5, _ => exact Dep.at_85
  | 6, _ => exact Dep.at_86
  | 7, _ => exact Dep.at_87
  | 8, _ => exact Dep.at_88
  | 9, _ => exact Dep.at_89
  | 10, _ => exact Dep.at_90
  | 11, _ => exact Dep.at_91
  | 12, _ => exact Dep.at_92
  | 13, _ => exact Dep.at_93
  | 14, _ => exact Dep.at_94
  | 15, _ => exact Dep.at_95
  | m + 16, h => exact absurd h (by omega)
theorem Dep.row_6 (n : Nat) (h1 : 96 ≤ n) (h2 : n < 112) : Dep.GoodAt n := by
  have e : n = 96 + (n - 96) := by omega
  have h3 : n - 96 < 16 := by omega
  rw [e]
  generalize n - 96 = m at h3
  match m, h3 with
  | 0, _ => exact Dep.at_96
  | 1, _ => exact Dep.at_97
  | 2, _ => exact Dep.at_98
  | 3, _ => exact Dep.at_99
  | 4, _ => exact Dep.at_100
  | 5, _ => exact Dep.at_101
  | 6, _ => exact Dep.at_102
  | 7, _ => exact Dep.at_103
  | 8, _ => exact Dep.at_104
  | 9, _ => exact Dep.at_105
  | 10, _ => exact Dep.at_106
  | 11, _ => exact Dep.at_107
  | 12, _ => exact Dep.at_108
  | 13, _ => exact Dep.at_109
  | 14, _ => exact Dep.at_110
  | 15, _ => exact Dep.at_111
  | m + 16, h => exact absurd h (by omega)
theorem Dep.row_7 (n : Nat) (h1 : 112 ≤ n) (h2 : n < 128) : Dep.GoodAt n := by
  have e : n = 112 + (n - 112) := by omega
  have h3 : n - 112 < 16 := by omega
  rw [e]
  generalize n - 112 = m at h3
  match m, h3 with
  | 0, _ => exact Dep.at_112
  | 1, _ => exact Dep.at_113
  | 2, _ => exact Dep.at_114
  | 3, _ => exact Dep.at_115
  | 4, _ => exact Dep.at_116
  | 5, _ => exact Dep.at_117
  | 6, _ => exact Dep.at_118
  | 7, _ => exact Dep.at_119
  | 8, _ => exact Dep.at_120
  | 9, _ => exact Dep.at_121
  | 10, _ => exact Dep.at_122
  | 11, _ => exact Dep.at_123
  | 12, _ => exact Dep.at_124
  | 13, _ => exact Dep.at_125
  | 14, _ => exact Dep.at_126
  | 15, _ => exact Dep.at_127
  | m + 16, h => exact absurd h (by omega)
theorem Dep.row_8 (n : Nat) (h1 : 128 ≤ n) (h2 : n < 144) : Dep.GoodAt n := by
  have e : n = 128 + (n - 128) := by omega
  have h3 : n - 128 < 16 := by omega
  rw [e]
  generalize n - 128 = m at h3
  match m, h3 with
  | 0, _ => exact Dep.at_128
  | 1, _ => exact Dep.at_129
  | 2, _ => exact Dep.at_130
  | 3, _ => exact Dep.at_131
  | 4, _ => exact Dep.at_132
  | 5, _ => exact Dep.at_133
  | 6, _ => exact Dep.at_134
  | 7, _ => exact Dep.at_135
  | 8, _ => exact Dep.at_136
  | 9, _ => exact Dep.at_137
  | 10, _ => exact Dep.at_138
  | 11, _ => exact Dep.at_139
  | 12, _ => exact Dep.at_140
  | 13, _ => exact Dep.at_141
  | 14, _ => exact Dep.at_142
  | 15, _ => exact Dep.at_143
  | m + 16, h => exact absurd h (by omega)
theorem Dep.row_9 (n : Nat) (h1 : 144 ≤ n) (h2 : n < 160) : Dep.GoodAt n := by
  have e : n = 144 + (n - 144) := by omega
  have h3 : n - 144 < 16 := by omega
  rw [e]
  generalize n - 144 = m at h3
  match m, h3 with
  | 0, _ => exact Dep.at_144
  | 1, _ => exact Dep.at_145
  | 2, _ => exact Dep.at_146
  | 3, _ => exact Dep.at_147
  | 4, _ => exact Dep.at_148
  | 5, _ => exact Dep.at_149
  | 6, _ => exact Dep.at_150
  | 7, _ => exact Dep.at_151
  | 8, _ => exact Dep.at_152
  | 9, _ => exact Dep.at_153
  | 10, _ => exact Dep.at_154
  | 11, _ => exact Dep.at_155
  | 12, _ => exact Dep.at_156
  | 13, _ => exact Dep.at_157
  | 14, _ => exact Dep.at_158
  | 15, _ => exact Dep.at_159
  | m + 16, h => exact absurd h (by omega)
theorem Dep.row_10 (n : Nat) (h1 : 160 ≤ n) (h2 : n < 176) : Dep.GoodAt n := by
  have e : n = 160 + (n - 160) := by omega
  have h3 : n - 160 < 16 := by omega
  rw [e]
  generalize n - 160 = m at h3
  match m, h3 with
  | 0, _ => exact Dep.at_160
  | 1, _ => exact Dep.at_161
  | 2, _ => exact Dep.at_162
  | 3, _ => exact Dep.at_163
  | 4, _ => exact Dep.at_164
  | 5, _ => exact Dep.at_165
  | 6, _ => exact Dep.at_166
  | 7, _ => exact Dep.at_167
  | 8, _ => exact Dep.at_168
  | 9, _ => exact Dep.at_169
  | 10, _ => exact Dep.at_170
  | 11, _ => exact Dep.at_171
  | 12, _ => exact Dep.at_172
  | 13, _ => exact Dep.at_173
  | 14, _ => exact Dep.at_174
  | 15, _ => exact Dep.at_175
  | m + 16, h => exact absurd h (by omega)
theorem Dep.row_11 (n : Nat) (h1 : 176 ≤ n) (h2 : n < 192) : Dep.GoodAt n := by
  have e : n = 176 + (n - 176) := by omega
  have h3 : n - 176 < 16 := by omega
  rw [e]
  generalize n - 176 = m at h3
  match m, h3 with
  | 0, _ => exact Dep.at_176
  | 1, _ => exact Dep.at_177
  | 2, _ => exact Dep.at_178
  | 3, _ => exact Dep.at_179
  | 4, _ => exact Dep.at_180
  | 5, _ => exact Dep.at_181
  | 6, _ => exact Dep.at_182
  | 7, _ => exact Dep.at_183
  | 8, _ => exact Dep.at_184
  | 9, _ => exact Dep.at_185
  | 10, _ => exact Dep.at_186
  | 11, _ => exact Dep.at_187
  | 12, _ => exact Dep.at_188
  | 13, _ => exact Dep.at_189
  | 14, _ => exact Dep.at_190
  | 15, _ => exact Dep.at_191
  | m + 16, h => exact absurd h (by omega)
theorem Dep.row_12 (n : Nat) (h1 : 192 ≤ n) (h2 : n < 208) : Dep.GoodAt n := by
  have e : n = 192 + (n - 192) := by omega
  have h3 : n - 192 < 16 := by omega
  rw [e]
  generalize n - 192 = m at h3
  match m, h3 with
  | 0, _ => exact Dep.at_192
  | 1, _ => exact Dep.at_193
  | 2, _ => exact Dep.at_194
  | 3, _ => exact Dep.at_195
  | 4, _ => exact Dep.at_196
  | 5, _ => exact Dep.at_197
  | 6, _ => exact Dep.at_198
  | 7, _ => exact Dep.at_199
  | 8, _ => exact Dep.at_200
  | 9, _ => exact Dep.at_201
  | 10, _ => exact Dep.at_202
  | 11, _ => exact Dep.at_203
  | 12, _ => exact Dep.at_204
  | 13, _ => exact Dep.at_205
  | 14, _ => exact Dep.at_206
  | 15, _ => exact Dep.at_207
  | m + 16, h => exact absurd h (by omega)
theorem Dep.row_13 (n : Nat) (h1 : 208 ≤ n) (h2 : n < 224) : Dep.GoodAt n := by
  have e : n = 208 + (n - 208) := by omega
  have h3 : n - 208 < 16 := by omega
  rw [e]
  generalize n - 208 = m at h3
  match m, h3 with
  | 0, _ => exact Dep.at_208
  | 1, _ => exact Dep.at_209
  | 2, _ => exact Dep.at_210
  | 3, _ => exact Dep.at_211
  | 4, _ => exact Dep.at_212
  | 5, _ => exact Dep.at_213
  | 6, _ => exact Dep.at_214
  | 7, _ => exact Dep.at_215
  | 8, _ => exact Dep.at_216
  | 9, _ => exact Dep.at_217
  | 10, _ => exact Dep.at_218
  | 11, _ => exact Dep.at_219
  | 12, _ => exact Dep.at_220
  | 13, _ => exact Dep.at_221
  | 14, _ => exact Dep.at_222
  | 15, _ => exact Dep.at_223
  | m + 16, h => exact absurd h (by omega)
theorem Dep.row_14 (n : Nat) (h1 : 224 ≤ n) (h2 : n < 240) : Dep.GoodAt n := by
  have e : n = 224 + (n - 224) := by omega
  have h3 : n - 224 < 16 := by omega
  rw [e]
  generalize n - 224 = m at h3
  match m, h3 with
  | 0, _ => exact Dep.at_224
  | 1, _ => exact Dep.at_225
  | 2, _ => exact Dep.at_226
  | 3, _ => exact Dep.at_227
  | 4, _ => exact Dep.at_228
  | 5, _ => exact Dep.at_229
  | 6, _ => exact Dep.at_230
  | 7, _ => exact Dep.at_231
  | 8, _ => exact Dep.at_232
  | 9, _ => exact Dep.at_233
  | 10, _ => exact Dep.at_234
  | 11, _ => exact Dep.at_235
  | 12, _ => exact Dep.at_236
  | 13, _ => exact Dep.at_237
  | 14, _ => exact Dep.at_238
  | 15, _ => exact Dep.at_239
  | m + 16, h => exact absurd h (by omega)
theorem Dep.row_15 (n : Nat) (h1 : 240 ≤ n) (h2 : n < 256) : Dep.GoodAt n := by
  have e : n = 240 + (n - 240) := by omega
  have h3 : n - 240 < 16 := by omega
  rw [e]
  generalize n - 240 = m at h3
  match m, h3 with
  | 0, _ => exact Dep.at_240
  | 1, _ => exact Dep.at_241
  | 2, _ => exact Dep.at_242
  | 3, _ => exact Dep.at_243
  | 4, _ => exact Dep.at_244
  | 5, _ => exact Dep.at_245
  | 6, _ => exact Dep.at_246
  | 7, _ => exact Dep.at_247
  | 8, _ => exact Dep.at_248
  | 9, _ => exact Dep.at_249
  | 10, _ => exact Dep.at_250
  | 11, _ => exact Dep.at_251
  | 12, _ => exact Dep.at_252
  | 13, _ => exact Dep.at_253
  | 14, _ => exact Dep.at_254
  | 15, _ => exact Dep.at_255
  | m + 16, h => exact absurd h (by omega)

/-- The table is right for every opcode it covers. -/
theorem depOf_good (op : UInt8) : ∀ d, depOf op = some d → d.Good (Cpu.body op) := by
  have h : op = UInt8.ofNat op.toNat := by simp
  rw [h]
  have hlt := op.toNat_lt
  generalize op.toNat = n at hlt
  show Dep.GoodAt n
  by_cases h0 : n < 16
  · exact Dep.row_0 n (by omega) h0
  by_cases h1 : n < 32
  · exact Dep.row_1 n (by omega) h1
  by_cases h2 : n < 48
  · exact Dep.row_2 n (by omega) h2
  by_cases h3 : n < 64
  · exact Dep.row_3 n (by omega) h3
  by_cases h4 : n < 80
  · exact Dep.row_4 n (by omega) h4
  by_cases h5 : n < 96
  · exact Dep.row_5 n (by omega) h5
  by_cases h6 : n < 112
  · exact Dep.row_6 n (by omega) h6
  by_cases h7 : n < 128
  · exact Dep.row_7 n (by omega) h7
  by_cases h8 : n < 144
  · exact Dep.row_8 n (by omega) h8
  by_cases h9 : n < 160
  · exact Dep.row_9 n (by omega) h9
  by_cases h10 : n < 176
  · exact Dep.row_10 n (by omega) h10
  by_cases h11 : n < 192
  · exact Dep.row_11 n (by omega) h11
  by_cases h12 : n < 208
  · exact Dep.row_12 n (by omega) h12
  by_cases h13 : n < 224
  · exact Dep.row_13 n (by omega) h13
  by_cases h14 : n < 240
  · exact Dep.row_14 n (by omega) h14
  exact Dep.row_15 n (by omega) (by omega)

end NES
