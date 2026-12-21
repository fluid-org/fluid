import { on } from "node:events";
import { stdin, stdout } from "node:process";
import { createInterface } from "node:readline";

export function openTerminal(){
    const isTerminal = stdin.isTTY === true && stdout.isTTY === true;
    const reader = createInterface({
        input: stdin,
        output: stdout,
        terminal: isTerminal,
        prompt: "explain> "
    });
    const lines = on(reader, "line", { close: ["close"] });
    return { reader, lines, isTerminal };
}

export function closeTerminal({ reader }){
    return () => reader.close();
}

export function readLineImpl({ reader, lines, isTerminal }){
    return async () => {
        if(isTerminal) reader.prompt(true);
        const { done, value } = await lines.next();
        return done ? null : value[0];
    };
}
