func main() => integer
begin
    let p = TRUE;
    let q = TRUE;
    let x = 3;
    return if (if p then q else FALSE) then x else 0;
end;
