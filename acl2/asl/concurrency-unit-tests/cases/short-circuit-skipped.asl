var calls: integer = 0;

func probe() => boolean
begin
    calls = calls + 1;
    return TRUE;
end;

func main() => integer
begin
    let enabled = FALSE;
    let result = enabled && probe();
    return if result then 1 else 0;
end;
