func main() => integer
begin
    let x = 4;
    let p = TRUE;
    let lo = 4;
    let alt = 7;
    let matched = x IN {(if p then lo else alt)};
    return if matched then 1 else 0;
end;
