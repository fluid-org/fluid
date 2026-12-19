import { stdout } from "node:process";

export const stdoutIsTTY = () => stdout.isTTY === true;
export const stdoutColumns = () => stdout.columns ?? 0;
