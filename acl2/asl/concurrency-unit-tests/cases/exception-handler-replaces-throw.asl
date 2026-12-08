type Signal of exception {payload: integer};
type Other of exception {payload: integer};

func main() => integer
begin
    try
        try
            throw Signal {payload = 7};
        catch
            when e: Signal => throw Other {payload = e.payload + 1};
            when Other => return 91;
            otherwise => return 92;
        end;
    catch
        when next: Other => return next.payload;
    end;
end;
