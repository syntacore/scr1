src_dir := $(CURDIR)
asm_src := branch_prediction.S
ld_script := $(inc_dir)/link.ld
LDFLAGS := -nostartfiles -nostdlib -march=rv32$(ARCH)_zicsr_zifencei -mabi=$(ABI)
include $(inc_dir)/common.mk

default: $(bld_dir)/branch_prediction.elf $(bld_dir)/branch_prediction.hex $(bld_dir)/branch_prediction.dump
	echo branch_prediction.hex >> $(bld_dir)/test_info
