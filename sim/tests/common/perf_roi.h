#ifndef SCR1_PERF_ROI_H
#define SCR1_PERF_ROI_H

#ifdef SCR1_PERF_MONITOR
#define SCR1_ROI_TIMER __attribute__((noinline,noclone))
#define SCR1_ROI_MARK(name) __asm__ volatile (".global " #name "\n" #name ": nop" ::: "memory")
#else
#define SCR1_ROI_TIMER
#define SCR1_ROI_MARK(name) ((void)0)
#endif

#endif
